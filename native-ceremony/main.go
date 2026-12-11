// A range verifier for the original, signed Ethereum ceremony handoffs.
package main

import (
	"bytes"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"runtime"

	"github.com/decred/dcrd/dcrec/secp256k1/v4/ecdsa"
	blst "github.com/supranational/blst/bindings/go"
	"golang.org/x/crypto/sha3"
)

const origin = "8ed1c73857e77ae98ea23e36cdcf828ccbf32b423fddc7480de658f9d116c848"
const header = 240
const rowBytes = 853
const dst = "BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_POP_"
const pubType = "contributionPubkey(uint256 numG1Powers,uint256 numG2Powers,bytes potPubkey)"

func keccak(parts ...[]byte) []byte {
	h := sha3.NewLegacyKeccak256()
	for _, p := range parts {
		h.Write(p)
	}
	return h.Sum(nil)
}
func word(n uint64) []byte { var b [32]byte; binary.BigEndian.PutUint64(b[24:], n); return b[:] }

var domain = keccak(keccak([]byte("EIP712Domain(string name,string version,uint256 chainId)")), keccak([]byte("Ethereum KZG Ceremony")), keccak([]byte("1.0")), word(1))
var subType = keccak([]byte(pubType))
var primary = keccak([]byte("PoTPubkeys(contributionPubkey[] potPubkeys)" + pubType))

func signedKeys(address, signature []byte, public [4][]byte) bool {
	var hashes []byte
	for j, y := range public {
		hashes = append(hashes, keccak(subType, word(uint64(4096)<<j), word(65), keccak(y))...)
	}
	digest := keccak([]byte{0x19, 1}, domain, keccak(primary, keccak(hashes)))
	v := signature[64]
	if v == 0 || v == 1 {
		v += 27
	}
	if v != 27 && v != 28 {
		return false
	}
	compact := append([]byte{v}, signature[:64]...)
	key, _, err := ecdsa.RecoverCompact(compact, digest)
	return err == nil && bytes.Equal(keccak(key.SerializeUncompressed()[1:])[12:], address)
}
func g1(b []byte) (*blst.P1Affine, error) {
	p := new(blst.P1Affine).Uncompress(b)
	if p == nil || !p.KeyValidate() || !bytes.Equal(p.Compress(), b) {
		return nil, errors.New("invalid G1")
	}
	return p, nil
}
func g2(b []byte) (*blst.P2Affine, error) {
	p := new(blst.P2Affine).Uncompress(b)
	if p == nil || !p.KeyValidate() || !bytes.Equal(p.Compress(), b) {
		return nil, errors.New("invalid G2")
	}
	return p, nil
}

type entry struct {
	prev, next, receipt *blst.P1Affine
	key                 *blst.P2Affine
}
type row struct {
	idHash *blst.P1Affine
	tracks [4]entry
}

func decode(data []byte) ([]row, error) {
	if len(data) < header || string(data[:8]) != "PRKZGA01" || hex.EncodeToString(data[8:40]) != origin {
		return nil, errors.New("origin or format")
	}
	first := uint64(binary.BigEndian.Uint32(data[40:44]))
	n := uint64(binary.BigEndian.Uint32(data[44:48]))
	if first < 1 || n < 1 || first+n-1 > 141416 || uint64(len(data)) != header+n*rowBytes {
		return nil, errors.New("range or length")
	}
	off := 48
	take := func(n int) []byte { b := data[off : off+n]; off += n; return b }
	var prev [4]*blst.P1Affine
	for j := range prev {
		p, err := g1(take(48))
		if err != nil {
			return nil, err
		}
		prev[j] = p
	}
	rows := make([]row, n)
	for i := range rows {
		r := &rows[i]
		addr, sig := take(20), take(65)
		r.idHash = blst.HashToG1([]byte("eth|0x"+hex.EncodeToString(addr)), []byte(dst)).ToAffine()
		var keys [4][]byte
		for j := range r.tracks {
			next, err := g1(take(48))
			if err != nil {
				return nil, err
			}
			keys[j] = take(96)
			key, err := g2(keys[j])
			if err != nil {
				return nil, err
			}
			proof, err := g1(take(48))
			if err != nil {
				return nil, err
			}
			r.tracks[j] = entry{prev[j], next, proof, key}
			prev[j] = next
		}
		if !signedKeys(addr, sig, keys) {
			return nil, fmt.Errorf("account signature at %d", first+uint64(i))
		}
	}
	return rows, nil
}
func randomBytes(n int) []byte {
	b := make([]byte, n)
	if _, err := rand.Read(b); err != nil {
		panic(err)
	}
	return b
}
func point(p *blst.P1Affine) *blst.P1 { v := new(blst.P1); v.FromAffine(p); return v }

// Independent checks provide a deterministic cross-check of every input equation.
func individual(rows []row) bool {
	generator := blst.P2Generator().ToAffine()
	for _, r := range rows {
		for _, t := range r.tracks {
			for _, p := range [][2]*blst.P1Affine{{t.prev, t.next}, {r.idHash, t.receipt}} {
				if !blst.Fp12FinalVerify(blst.Fp12MillerLoop(t.key, p[0]), blst.Fp12MillerLoop(generator, p[1])) {
					return false
				}
			}
		}
	}
	return true
}

// The extra bit in fused mode pays for the two polynomial failure events.
func weights(count, bits int) []byte {
	width := (bits + 7) / 8
	b := randomBytes(count * width)
	if bits%8 != 0 {
		for k := width - 1; k < len(b); k += width {
			b[k] &= byte((1 << (bits % 8)) - 1)
		}
	}
	return b
}
func batch(rows []row, mode string) bool {
	fused := mode == "fused" || mode == "issue"
	bits := 128
	if fused {
		bits = 129
	}
	width := (bits + 7) / 8
	count := 4 * len(rows)
	alpha := weights(count, bits)
	var beta []byte
	sigCoeff := alpha
	if !fused {
		sigCoeff = weights(count, bits)
	} else {
		beta = weights(1, bits)
	}
	var ps []blst.P1Affine
	var qs []blst.P2Affine
	var ends, sigs []*blst.P1Affine
	pair := func(p *blst.P1Affine, q *blst.P2Affine) { ps = append(ps, *p); qs = append(qs, *q) }
	for i, r := range rows {
		var idTerm *blst.P1
		var keys [4]*blst.P2Affine
		if fused {
			idTerm = point(r.idHash).MultAssign(beta)
		}
		for j, t := range r.tracks {
			k := (4*i + j) * width
			left := point(t.prev)
			if fused {
				left.AddAssign(idTerm)
			}
			left.MultAssign(alpha[k:k+width], bits)
			if mode == "replay" {
				left.AddAssign(point(r.idHash).MultAssign(sigCoeff[k:k+width], bits))
			}
			pair(left.ToAffine(), t.key)
			ends = append(ends, t.next)
			sigs = append(sigs, t.receipt)
			keys[j] = t.key
		}
		if mode == "grouped" {
			pair(r.idHash, blst.P2AffinesMult(keys[:], sigCoeff[64*i:64*(i+1)], 128).ToAffine())
		}
	}
	rhs := blst.P1AffinesMult(ends, alpha, bits)
	srhs := blst.P1AffinesMult(sigs, sigCoeff, bits)
	if fused {
		srhs.MultAssign(beta)
	}
	rhs.AddAssign(srhs)
	var negative blst.P1
	negative.SubAssign(rhs)
	pair(negative.ToAffine(), blst.P2Generator().ToAffine())
	result := blst.Fp12MillerLoopN(qs, ps)
	result.FinalExp()
	one := blst.Fp12One()
	return result.Equals(&one)
}
func read(path string) ([]byte, error) { return os.ReadFile(path) }
func run(args []string) error {
	if len(args) == 3 && args[0] == "keygen" {
		pub, priv, e := ed25519.GenerateKey(rand.Reader)
		if e != nil {
			return e
		}
		if e = os.WriteFile(args[1], priv, 0600); e != nil {
			return e
		}
		return os.WriteFile(args[2], pub, 0644)
	}
	if len(args) < 3 {
		return errors.New("expected mode, approved slice hash, and evidence path")
	}
	mode := args[0]
	digest, err := hex.DecodeString(args[1])
	if err != nil || len(digest) != 32 {
		return errors.New("invalid pin")
	}
	evidence, err := read(args[2])
	if err != nil {
		return err
	}
	claim := append([]byte("ProofRelay/KZG-signed-handoffs/v1/accept\x00"), digest...)
	if mode == "direct" && len(args) == 4 {
		pub, err := read(args[3])
		if err != nil {
			return err
		}
		if len(pub) != 32 || !ed25519.Verify(pub, claim, evidence) {
			return errors.New("delegated signature")
		}
		return nil
	}
	hash := sha256.Sum256(evidence)
	if !bytes.Equal(hash[:], digest) {
		return errors.New("slice digest")
	}
	rows, err := decode(evidence)
	if err != nil {
		return err
	}
	switch mode {
	case "individual":
		if !individual(rows) {
			return errors.New("individual equation")
		}
	case "replay", "grouped", "fused", "issue":
		if !batch(rows, mode) {
			return errors.New("batched equation")
		}
	default:
		return errors.New("unknown mode")
	}
	if mode == "issue" {
		if len(args) != 5 {
			return errors.New("issue requires signer key and output")
		}
		priv, err := read(args[3])
		if err != nil {
			return err
		}
		if len(priv) != 64 {
			return errors.New("signer key")
		}
		return os.WriteFile(args[4], ed25519.Sign(priv, claim), 0644)
	}
	return nil
}
func main() {
	runtime.GOMAXPROCS(1)
	blst.SetMaxProcs(1)
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
