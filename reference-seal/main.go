package main

import (
	"bytes"
	crand "crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"github.com/consensys/gnark-crypto/ecc"
	bn "github.com/consensys/gnark-crypto/ecc/bn254"
	"github.com/consensys/gnark/backend/groth16"
	gb "github.com/consensys/gnark/backend/groth16/bn254"
	"github.com/consensys/gnark/constraint"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	fcs "github.com/consensys/gnark/frontend/cs"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/std/algebra"
	"github.com/consensys/gnark/std/algebra/algopts"
	"github.com/consensys/gnark/std/algebra/emulated/sw_bn254"
	"github.com/consensys/gnark/std/math/emulated"
	rec "github.com/consensys/gnark/std/recursion/groth16"
	"io"
	"math/big"
	"os"
	"path/filepath"
	"runtime"
	"time"
)

type Matrix [][][]json.RawMessage
type Shape struct {
	VerifierMode                       string `json:"verifier_mode,omitempty"`
	OmitPaddingForTest                 bool   `json:"-"`
	Version                            string
	Capacity, Rows, Publics, Witnesses int
	A, B, C                            Matrix
	Ark                                [][]string `json:"poseidon_ark"`
	Mds                                [][]string `json:"poseidon_mds"`
	VK                                 struct {
		Alpha              []string
		Beta, Gamma, Delta [][]string
		K                  [][]string
	} `json:"local_vk"`
	KeyLimbs []string `json:"local_key_limbs"`
}
type P struct {
	A, C []string
	B    [][]string
}
type Assignment struct {
	Public, Witness []string
	Proofs          []P
	Events          int
	Root            string `json:"archive_root"`
	Challenge       string `json:"challenge"`
	ViewRoot        string `json:"view_root"`
	PaddingProofs   []P    `json:"padding_proofs"`
}
type LP struct {
	A sw_bn254.G1Affine
	B sw_bn254.G2Affine
	C sw_bn254.G1Affine
}
type Circuit struct {
	U        []frontend.Variable `gnark:",public"`
	Root     frontend.Variable   `gnark:",public"`
	R        frontend.Variable   `gnark:",public"`
	ViewRoot frontend.Variable   `gnark:",public"`
	W        []frontend.Variable
	Proofs   []LP
	S        *Shape                                                                `gnark:"-"`
	VK       rec.VerifyingKey[sw_bn254.G1Affine, sw_bn254.G2Affine, sw_bn254.GTEl] `gnark:"-"`
}

func must(e error) {
	if e != nil {
		panic(e)
	}
}
func bigN(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic("nondecimal")
	}
	return v
}
func poseidon(api frontend.API, s *Shape, v []frontend.Variable) frontend.Variable {
	st := []frontend.Variable{0, 0, 0}
	pos := 0
	perm := func() {
		for r := 0; r < 65; r++ {
			for j := 0; j < 3; j++ {
				st[j] = api.Add(st[j], bigN(s.Ark[r][j]))
				if r < 4 || r >= 61 || j == 0 {
					x := api.Mul(st[j], st[j])
					st[j] = api.Mul(x, x, st[j])
				}
			}
			next := make([]frontend.Variable, 3)
			for i := 0; i < 3; i++ {
				next[i] = 0
				for j := 0; j < 3; j++ {
					next[i] = api.Add(next[i], api.Mul(bigN(s.Mds[i][j]), st[j]))
				}
			}
			st = next
		}
	}
	for _, x := range v {
		if pos == 2 {
			perm()
			pos = 0
		}
		st[1+pos] = api.Add(st[1+pos], x)
		pos++
	}
	perm()
	return st[1]
}
func (c *Circuit) Define(api frontend.API) error {
	s := c.S
	if len(c.U) != 22 || s.Publics != 22 {
		return fmt.Errorf("public shape")
	}
	get := func(j int) frontend.Variable {
		if j == 0 {
			return 1
		}
		if j <= 22 {
			return c.U[j-1]
		}
		return c.W[j-23]
	}
	linear := func(row [][]json.RawMessage) frontend.Variable {
		var v frontend.Variable = 0
		for _, t := range row {
			var a string
			var j int
			must(json.Unmarshal(t[0], &a))
			must(json.Unmarshal(t[1], &j))
			v = api.Add(v, api.Mul(bigN(a), get(j)))
		}
		return v
	}
	if len(s.A) != len(s.B) || len(s.A) != len(s.C) {
		return fmt.Errorf("matrix shape")
	}
	for i := range s.A {
		api.AssertIsEqual(api.Mul(linear(s.A[i]), linear(s.B[i])), linear(s.C[i]))
	}
	eq := make([]frontend.Variable, s.Capacity+1)
	var sum frontend.Variable = 0
	for k := 1; k <= s.Capacity; k++ {
		eq[k] = api.IsZero(api.Sub(c.U[0], k))
		sum = api.Add(sum, eq[k])
	}
	api.AssertIsEqual(sum, 1)
	initial := []frontend.Variable{0x4152433232, c.U[0], poseidon(api, s, c.U)}
	for _, x := range s.KeyLimbs {
		initial = append(initial, bigN(x))
	}
	root := poseidon(api, s, initial)
	f, e := emulated.NewField[sw_bn254.ScalarField](api)
	if e != nil {
		return e
	}
	fq, e := emulated.NewField[sw_bn254.BaseField](api)
	if e != nil {
		return e
	}
	curve, e := algebra.GetCurve[sw_bn254.ScalarField, sw_bn254.G1Affine](api)
	if e != nil {
		return e
	}
	localVerifier, e := rec.NewVerifier[sw_bn254.ScalarField, sw_bn254.G1Affine, sw_bn254.G2Affine, sw_bn254.GTEl](api)
	if e != nil {
		return e
	}
	if s.VerifierMode != "" && s.VerifierMode != "batch" && s.VerifierMode != "independent" && s.VerifierMode != "full-transcript" {
		return fmt.Errorf("local verifier mode")
	}
	pairing, e := sw_bn254.NewPairing(api)
	if e != nil {
		return e
	}
	if s.VerifierMode != "full-transcript" {
		api.AssertIsDifferent(c.R, 0)
	}
	// One typed full-message hash: no intermediate root substitutes for the packets.
	transcript := []frontend.Variable{0x46533233, s.Capacity}
	transcript = append(transcript, c.U...)
	for _, x := range s.KeyLimbs {
		transcript = append(transcript, bigN(x))
	}
	var weight frontend.Variable = 1
	var total frontend.Variable = 0
	sums := make([]frontend.Variable, 26)
	for j := range sums {
		sums[j] = 0
	}
	left := make([]*sw_bn254.G1Affine, 0, s.Capacity+3)
	right := make([]*sw_bn254.G2Affine, 0, s.Capacity+3)
	cs := make([]*sw_bn254.G1Affine, 0, s.Capacity)
	weights := make([]*emulated.Element[sw_bn254.ScalarField], 0, s.Capacity)
	for i, p := range c.Proofs {
		var active frontend.Variable = 0
		for k := i + 1; k <= s.Capacity; k++ {
			active = api.Add(active, eq[k])
		}
		x := make([]frontend.Variable, 26)
		w := rec.Witness[sw_bn254.ScalarField]{Public: make([]emulated.Element[sw_bn254.ScalarField], 26)}
		for j := 0; j < 26; j++ {
			x[j] = api.Select(active, c.W[(32+j)*s.Rows+i], c.W[(32+j)*s.Rows])
			z := f.FromBits(api.ToBinary(x[j], 254)...)
			f.AssertIsInRange(z)
			w.Public[j] = *z
		}
		pairing.AssertIsOnG1(&p.A)
		pairing.AssertIsOnG1(&p.C)
		pairing.AssertIsOnG2(&p.B)
		if s.VerifierMode == "independent" {
			proof := rec.Proof[sw_bn254.G1Affine, sw_bn254.G2Affine]{Ar: p.A, Bs: p.B, Krs: p.C}
			if err := localVerifier.AssertProof(c.VK, proof, w, rec.WithCompleteArithmetic()); err != nil {
				return err
			}
		} else {
			scalar := f.FromBits(api.ToBinary(weight, 254)...)
			f.AssertIsInRange(scalar)
			left = append(left, curve.ScalarMul(&p.A, scalar, algopts.WithCompleteArithmetic()))
			right = append(right, &p.B)
			cs = append(cs, &p.C)
			weights = append(weights, scalar)
			total = api.Add(total, weight)
			for j := range sums {
				sums[j] = api.Add(sums[j], api.Mul(weight, x[j]))
			}
			weight = api.Mul(weight, c.R)
		}
		transcript = append(transcript, i)
		transcript = append(transcript, x...)
		row := []frontend.Variable{0x524f573232, root, i}
		row = append(row, x...)
		for ci, coord := range []*emulated.Element[sw_bn254.BaseField]{&p.A.X, &p.A.Y, &p.B.P.X.A0, &p.B.P.X.A1, &p.B.P.Y.A0, &p.B.P.Y.A1, &p.C.X, &p.C.Y} {
			fq.AssertIsInRange(coord)
			if len(coord.Limbs) != 4 {
				return fmt.Errorf("coordinate shape")
			}
			zeroCoords := []*emulated.Element[sw_bn254.BaseField]{&c.Proofs[0].A.X, &c.Proofs[0].A.Y, &c.Proofs[0].B.P.X.A0, &c.Proofs[0].B.P.X.A1, &c.Proofs[0].B.P.Y.A0, &c.Proofs[0].B.P.Y.A1, &c.Proofs[0].C.X, &c.Proofs[0].C.Y}
			for li, l := range coord.Limbs {
				api.ToBinary(l, 64)
				row = append(row, l)
				transcript = append(transcript, l)
				if !s.OmitPaddingForTest {
					api.AssertIsEqual(api.Mul(api.Sub(1, active), api.Sub(l, zeroCoords[ci].Limbs[li])), 0)
				}
			}
		}
		root = api.Select(active, poseidon(api, s, row), root)
	}
	if s.VerifierMode == "full-transcript" {
		api.AssertIsEqual(c.R, poseidon(api, s, transcript))
	}
	if s.VerifierMode != "independent" {
		cm, e := curve.MultiScalarMul(cs, weights, algopts.WithCompleteArithmetic())
		if e != nil {
			return e
		}
		ks := make([]*emulated.Element[sw_bn254.ScalarField], 27)
		points := make([]*sw_bn254.G1Affine, 27)
		values := append([]frontend.Variable{total}, sums...)
		for j := range ks {
			ks[j] = f.FromBits(api.ToBinary(values[j], 254)...)
			f.AssertIsInRange(ks[j])
			points[j] = &c.VK.G1.K[j]
		}
		km, e := curve.MultiScalarMul(points, ks, algopts.WithCompleteArithmetic())
		if e != nil {
			return e
		}
		alpha := sw_bn254.G1Affine{}
		var nativeAlpha bn.G1Affine
		setG1(&nativeAlpha, s.VK.Alpha)
		alpha = sw_bn254.NewG1Affine(nativeAlpha)
		au := curve.ScalarMul(&alpha, ks[0], algopts.WithCompleteArithmetic())
		var beta bn.G2Affine
		setG2(&beta, s.VK.Beta)
		betaFixed := sw_bn254.NewG2AffineFixed(beta)
		left = append(left, cm, km, curve.Neg(au))
		right = append(right, &c.VK.G2.DeltaNeg, &c.VK.G2.GammaNeg, &betaFixed)
		if e := pairing.PairingCheck(left, right); e != nil {
			return e
		}
	}
	canonical := make([][]frontend.Variable, s.Capacity)
	n0eq := make([]frontend.Variable, s.Capacity+1)
	var n0sum frontend.Variable = 0
	for k := 0; k <= s.Capacity; k++ {
		n0eq[k] = api.IsZero(api.Sub(c.U[18], k))
		n0sum = api.Add(n0sum, n0eq[k])
	}
	api.AssertIsEqual(n0sum, 1)
	for t := 0; t < s.Capacity; t++ {
		var activeT frontend.Variable = 0
		for k := t + 1; k <= s.Capacity; k++ {
			activeT = api.Add(activeT, eq[k])
		}
		var laneT frontend.Variable = 0
		for k := 0; k <= t; k++ {
			laneT = api.Add(laneT, n0eq[k])
		}
		seqT := api.Sub(t+1, api.Mul(c.U[18], laneT))
		y := []frontend.Variable{0, 0, 0}
		var matches frontend.Variable = 0
		for i := 0; i < s.Capacity; i++ {
			var activeI frontend.Variable = 0
			for k := i + 1; k <= s.Capacity; k++ {
				activeI = api.Add(activeI, eq[k])
			}
			op := c.W[32*s.Rows+i]
			lane := api.Mul(op, api.Sub(op, 1), bigN("10944121435919637611123202872628637544274182200208017171849102093287904247809"))
			sel := api.Mul(activeI, activeT, api.IsZero(api.Sub(lane, laneT)), api.IsZero(api.Sub(c.W[(32+23)*s.Rows+i], seqT)))
			matches = api.Add(matches, sel)
			for j, col := range []int{0, 3, 7} {
				y[j] = api.Add(y[j], api.Mul(sel, c.W[(32+col)*s.Rows+i]))
			}
		}
		api.AssertIsEqual(matches, activeT)
		canonical[t] = y
	}
	merkle := make([]frontend.Variable, s.Capacity)
	for i, y := range canonical {
		merkle[i] = poseidon(api, s, []frontend.Variable{0x564c463232, i, y[0], y[1], y[2]})
	}
	for level := 0; len(merkle) > 1; level++ {
		next := make([]frontend.Variable, len(merkle)/2)
		for i := range next {
			next[i] = poseidon(api, s, []frontend.Variable{0x564e443232, level, merkle[2*i], merkle[2*i+1]})
		}
		merkle = next
	}
	api.AssertIsEqual(merkle[0], c.ViewRoot)
	api.AssertIsEqual(root, c.Root)
	return nil
}
func setG1(p *bn.G1Affine, v []string) {
	if len(v) != 2 {
		panic("G1 shape")
	}
	if bigN(v[0]).Sign() < 0 || bigN(v[1]).Sign() < 0 || bigN(v[0]).Cmp(ecc.BN254.BaseField()) >= 0 || bigN(v[1]).Cmp(ecc.BN254.BaseField()) >= 0 {
		panic("noncanonical G1 coordinate")
	}
	p.X.SetBigInt(bigN(v[0]))
	p.Y.SetBigInt(bigN(v[1]))
	if !p.IsOnCurve() || !p.IsInSubGroup() {
		panic("G1")
	}
}
func setG2(p *bn.G2Affine, v [][]string) {
	if len(v) != 2 || len(v[0]) != 2 || len(v[1]) != 2 {
		panic("G2 shape")
	}
	for _, row := range v {
		for _, x := range row {
			if bigN(x).Sign() < 0 || bigN(x).Cmp(ecc.BN254.BaseField()) >= 0 {
				panic("noncanonical G2 coordinate")
			}
		}
	}
	p.X.A0.SetBigInt(bigN(v[0][0]))
	p.X.A1.SetBigInt(bigN(v[0][1]))
	p.Y.A0.SetBigInt(bigN(v[1][0]))
	p.Y.A1.SetBigInt(bigN(v[1][1]))
	if !p.IsOnCurve() || !p.IsInSubGroup() {
		panic("G2")
	}
}
func localVK(s *Shape) rec.VerifyingKey[sw_bn254.G1Affine, sw_bn254.G2Affine, sw_bn254.GTEl] {
	v := new(gb.VerifyingKey)
	setG1(&v.G1.Alpha, s.VK.Alpha)
	setG2(&v.G2.Beta, s.VK.Beta)
	setG2(&v.G2.Gamma, s.VK.Gamma)
	setG2(&v.G2.Delta, s.VK.Delta)
	v.G1.K = make([]bn.G1Affine, len(s.VK.K))
	for i := range v.G1.K {
		setG1(&v.G1.K[i], s.VK.K[i])
	}
	z, e := rec.ValueOfVerifyingKeyFixed[sw_bn254.G1Affine, sw_bn254.G2Affine, sw_bn254.GTEl](v)
	must(e)
	return z
}
func parseLP(p P) LP {
	v := new(gb.Proof)
	setG1(&v.Ar, p.A)
	setG2(&v.Bs, p.B)
	setG1(&v.Krs, p.C)
	q, e := rec.ValueOfProof[sw_bn254.G1Affine, sw_bn254.G2Affine](v)
	must(e)
	return LP{q.Ar, q.Bs, q.Krs}
}
func readJ(path string, v any) { b, e := os.ReadFile(path); must(e); must(json.Unmarshal(b, v)) }
func writeJ(path string, v any) {
	b, e := json.MarshalIndent(v, "", "  ")
	must(e)
	must(os.WriteFile(path, append(b, '\n'), 0600))
}
func digest(path string) string {
	b, e := os.ReadFile(path)
	must(e)
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:])
}
func circuit(s *Shape, a *Assignment) *Circuit {
	c := &Circuit{U: make([]frontend.Variable, s.Publics), W: make([]frontend.Variable, s.Witnesses), Proofs: make([]LP, s.Capacity), S: s, VK: localVK(s)}
	if a != nil {
		if len(a.Public) != s.Publics || len(a.Witness) != s.Witnesses || a.Events < 1 || len(a.Proofs) != a.Events || a.Events > s.Capacity {
			panic("assignment shape")
		}
		for i := range c.U {
			c.U[i] = a.Public[i]
		}
		for i := range c.W {
			c.W[i] = a.Witness[i]
		}
		for i := range c.Proofs {
			j := i
			if j >= a.Events {
				j = 0
			}
			c.Proofs[i] = parseLP(a.Proofs[j])
			if i >= a.Events && len(a.PaddingProofs) > 0 {
				if len(a.PaddingProofs) != s.Capacity-a.Events {
					panic("padding count")
				}
				c.Proofs[i] = parseLP(a.PaddingProofs[i-a.Events])
			}
		}
		c.Root = a.Root
		c.R = a.Challenge
		c.ViewRoot = a.ViewRoot
	}
	return c
}
func save(path string, v io.WriterTo) {
	f, e := os.Create(path)
	must(e)
	_, e = v.WriteTo(f)
	must(e)
	must(f.Close())
}
func load(path string, v io.ReaderFrom) {
	b, e := os.ReadFile(path)
	must(e)
	r := bytes.NewReader(b)
	_, e = v.ReadFrom(r)
	must(e)
	if r.Len() != 0 {
		panic("serialized suffix")
	}
}
func output(v any) { b, e := json.Marshal(v); must(e); fmt.Println(string(b)) }

// The approved relation and keys are immutable for this process. Each job gets
// a fresh assignment, witness and backend proof; no agent witness is loaded.
type proverSession struct {
	shape Shape
	cs    constraint.ConstraintSystem
	pk    groth16.ProvingKey
	vk    groth16.VerifyingKey
}
type proveJob struct {
	Assignment string `json:"assignment"`
	Proof      string `json:"proof"`
}

func outputPaths(jobs []proveJob) error {
	if len(jobs) == 0 {
		return fmt.Errorf("empty proof job list")
	}
	seen := map[string]bool{}
	for _, job := range jobs {
		if job.Assignment == "" || job.Proof == "" {
			return fmt.Errorf("empty job path")
		}
		for _, path := range []string{job.Proof, viewPath(job.Proof)} {
			abs, e := filepath.Abs(path)
			if e != nil {
				return e
			}
			if seen[abs] {
				return fmt.Errorf("duplicate output path")
			}
			seen[abs] = true
			if _, e := os.Stat(path); e == nil {
				return fmt.Errorf("output already exists: %s", path)
			} else if !os.IsNotExist(e) {
				return e
			}
		}
	}
	return nil
}
func viewPath(path string) string { return path[:len(path)-len(filepath.Ext(path))] + ".view.json" }
func newProverSession(dir string) *proverSession {
	var m map[string]any
	readJ(filepath.Join(dir, "manifest.json"), &m)
	if m["shape_sha256"] != digest(filepath.Join(dir, "shape.json")) {
		panic("approved shape hash")
	}
	if m["vk_sha256"] != digest(filepath.Join(dir, "vk.bin")) {
		panic("pinned verifier key")
	}
	p := &proverSession{cs: groth16.NewCS(ecc.BN254), pk: groth16.NewProvingKey(ecc.BN254), vk: groth16.NewVerifyingKey(ecc.BN254)}
	readJ(filepath.Join(dir, "shape.json"), &p.shape)
	load(filepath.Join(dir, "circuit.bin"), p.cs)
	load(filepath.Join(dir, "vk.bin"), p.vk)
	path := filepath.Join(dir, "pk.raw")
	if _, e := os.Stat(path); e == nil {
		f, e := os.Open(path)
		must(e)
		defer f.Close()
		h := sha256.New()
		_, e = io.Copy(h, f)
		must(e)
		if m["trusted_pk_raw_sha256"] != hex.EncodeToString(h.Sum(nil)) {
			panic("trusted proving-key hash")
		}
		_, e = f.Seek(0, io.SeekStart)
		must(e)
		_, e = p.pk.UnsafeReadFrom(f)
		must(e)
		at, e := f.Seek(0, io.SeekCurrent)
		must(e)
		info, e := f.Stat()
		must(e)
		if at != info.Size() {
			panic("proving-key suffix")
		}
	} else if os.IsNotExist(e) {
		load(filepath.Join(dir, "pk.bin"), p.pk)
	} else {
		must(e)
	}
	return p
}
func (p *proverSession) prove(job proveJob) map[string]any {
	start := time.Now()
	var a Assignment
	readJ(job.Assignment, &a)
	w, e := frontend.NewWitness(circuit(&p.shape, &a), ecc.BN254.ScalarField())
	must(e)
	witnessMS := time.Since(start).Seconds() * 1000
	t := time.Now()
	proof, e := groth16.Prove(p.cs, p.pk, w)
	must(e)
	proveMS := time.Since(t).Seconds() * 1000
	public, e := w.Public()
	must(e)
	t = time.Now()
	must(groth16.Verify(proof, p.vk, public))
	selfVerifyMS := time.Since(t).Seconds() * 1000
	// A failed solve or verification cannot publish a certificate or reuse a sidecar.
	f, e := os.OpenFile(job.Proof, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	must(e)
	_, e = proof.WriteTo(f)
	must(e)
	must(f.Close())
	side, e := json.MarshalIndent(map[string]any{"view_root": a.ViewRoot}, "", "  ")
	must(e)
	sf, e := os.OpenFile(viewPath(job.Proof), os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	must(e)
	_, e = sf.Write(side)
	must(e)
	must(sf.Close())
	info, e := os.Stat(job.Proof)
	must(e)
	return map[string]any{"status": "pass", "witness_ms": witnessMS, "prove_ms": proveMS, "self_verify_ms": selfVerifyMS, "job_total_ms": time.Since(start).Seconds() * 1000, "proof_bytes": info.Size(), "constraints": p.cs.GetNbConstraints(), "archive_root": a.Root, "view_root": a.ViewRoot, "agent_private_witnesses_read": false}
}
func main() {
	runtime.GOMAXPROCS(4)
	if len(os.Args) < 4 {
		panic("compile|setup shape keys; prove keys assignment proof; verify keys public proof; check shape assignment")
	}
	cmd := os.Args[1]
	start := time.Now()
	switch cmd {
	case "compile", "setup":
		var s Shape
		readJ(os.Args[2], &s)
		dir := os.Args[3]
		must(os.Mkdir(dir, 0700))
		ccs, e := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, circuit(&s, nil))
		must(e)
		save(filepath.Join(dir, "circuit.bin"), ccs)
		compiled := time.Since(start).Seconds() * 1000
		b, e := os.ReadFile(os.Args[2])
		must(e)
		must(os.WriteFile(filepath.Join(dir, "shape.json"), b, 0600))
		version := "ProofRelay/v23/full-transcript-verifier"
		if s.VerifierMode == "independent" {
			version = "ProofRelay/v22/full-source-verifier"
		}
		m := map[string]any{"version": version, "capacity": s.Capacity, "constraints": ccs.GetNbConstraints(), "public_inputs": s.Publics + 3, "batch": s.VerifierMode != "independent", "local_verifier_mode": s.VerifierMode, "canonical_view": true, "compile_ms": compiled, "shape_sha256": digest(os.Args[2]), "local_key_limbs": s.KeyLimbs, "local_proofs_verified_inside_circuit": true, "gt_annotation_assumption": false}
		if cmd == "setup" {
			pk, vk, e := groth16.Setup(ccs)
			must(e)
			save(filepath.Join(dir, "pk.bin"), pk)
			save(filepath.Join(dir, "vk.bin"), vk)
			m["vk_sha256"] = digest(filepath.Join(dir, "vk.bin"))
			m["setup_total_ms"] = time.Since(start).Seconds() * 1000
		}
		writeJ(filepath.Join(dir, "manifest.json"), m)
		output(m)
	case "raw-key":
		dir := os.Args[2]
		pk := groth16.NewProvingKey(ecc.BN254)
		load(filepath.Join(dir, "pk.bin"), pk)
		f, e := os.Create(filepath.Join(dir, "pk.raw"))
		must(e)
		_, e = pk.WriteRawTo(f)
		must(e)
		must(f.Close())
		var m map[string]any
		readJ(filepath.Join(dir, "manifest.json"), &m)
		m["trusted_pk_raw_sha256"] = digest(filepath.Join(dir, "pk.raw"))
		writeJ(filepath.Join(dir, "manifest.json"), m)
		output(map[string]any{"status": "pass", "conversion_ms": time.Since(start).Seconds() * 1000})
	case "prove", "prove-many":
		dir := os.Args[2]
		var jobs []proveJob
		if cmd == "prove" {
			if len(os.Args) != 5 {
				panic("prove keys assignment proof")
			}
			jobs = []proveJob{{Assignment: os.Args[3], Proof: os.Args[4]}}
		} else {
			if len(os.Args) != 4 {
				panic("prove-many keys jobs.json")
			}
			data, e := os.ReadFile(os.Args[3])
			must(e)
			decoder := json.NewDecoder(bytes.NewReader(data))
			decoder.DisallowUnknownFields()
			must(decoder.Decode(&jobs))
			var extra any
			if decoder.Decode(&extra) != io.EOF {
				panic("job manifest suffix")
			}
		}
		must(outputPaths(jobs))
		session := newProverSession(dir)
		shared := time.Since(start).Seconds() * 1000
		if cmd == "prove-many" {
			output(map[string]any{"status": "loaded", "shared_load_ms": shared, "jobs": len(jobs), "capacity": session.shape.Capacity})
		}
		var items []map[string]any
		for i, job := range jobs {
			z := session.prove(job)
			z["job_index"] = i
			z["shared_load_ms"] = shared
			if cmd == "prove" {
				z["load_and_witness_ms"] = shared + z["witness_ms"].(float64)
				z["total_ms"] = time.Since(start).Seconds() * 1000
				output(z)
			} else {
				output(z)
				items = append(items, z)
			}
		}
		if cmd == "prove-many" {
			output(map[string]any{"status": "complete", "shared_load_ms": shared, "total_ms": time.Since(start).Seconds() * 1000, "jobs": items, "agent_private_witnesses_read": false})
		}
	case "verify":
		dir := os.Args[2]
		var m map[string]any
		readJ(filepath.Join(dir, "manifest.json"), &m)
		if m["vk_sha256"] != digest(filepath.Join(dir, "vk.bin")) {
			panic("pinned verifier key")
		}
		var a Assignment
		readJ(os.Args[3], &a)
		if len(a.Public) != 22 {
			panic("public count")
		}
		c := &Circuit{U: make([]frontend.Variable, 22), Root: a.Root, R: a.Challenge, ViewRoot: a.ViewRoot}
		for i := range c.U {
			c.U[i] = a.Public[i]
		}
		w, e := frontend.NewWitness(c, ecc.BN254.ScalarField(), frontend.PublicOnly())
		must(e)
		vk := groth16.NewVerifyingKey(ecc.BN254)
		load(filepath.Join(dir, "vk.bin"), vk)
		proof := groth16.NewProof(ecc.BN254)
		info, e := os.Stat(os.Args[4])
		must(e)
		if info.Size() > 1024*1024 {
			panic("proof size")
		}
		load(os.Args[4], proof)
		decode := time.Since(start).Seconds() * 1000
		must(groth16.Verify(proof, vk, w))
		output(map[string]any{"status": "pass", "total_verify_ms": time.Since(start).Seconds() * 1000, "decode_key_and_public_ms": decode, "proof_bytes": info.Size(), "source_and_local_verification_proved": true, "archive_capture_checked_here": false})
	case "check", "check-key":
		var s Shape
		shapePath := os.Args[2]
		if cmd == "check-key" {
			shapePath = filepath.Join(shapePath, "shape.json")
		}
		readJ(shapePath, &s)
		var a Assignment
		readJ(os.Args[3], &a)
		ccs := groth16.NewCS(ecc.BN254)
		var e error
		if cmd == "check-key" {
			load(filepath.Join(os.Args[2], "circuit.bin"), ccs)
		} else {
			ccs, e = frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, circuit(&s, nil))
		}
		must(e)
		w, e := frontend.NewWitness(circuit(&s, &a), ecc.BN254.ScalarField())
		must(e)
		_, e = ccs.Solve(w, solver.OverrideHint(solver.GetHintID(fcs.Bsb22CommitmentComputePlaceholder), func(mod *big.Int, in, out []*big.Int) error {
			for _, o := range out {
				v, err := crand.Int(crand.Reader, mod)
				if err != nil {
					return err
				}
				o.Set(v)
			}
			return nil
		}))
		must(e)
		output(map[string]any{"status": "pass", "constraints": ccs.GetNbConstraints(), "check_ms": time.Since(start).Seconds() * 1000})
	default:
		panic("unknown command")
	}
}
