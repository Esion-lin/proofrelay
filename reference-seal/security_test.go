package main

import (
	"github.com/consensys/gnark-crypto/ecc"
	"math/big"
	"path/filepath"
	"testing"
)

func nativeHash(s *Shape, v []*big.Int) *big.Int {
	q := ecc.BN254.ScalarField()
	st := []*big.Int{new(big.Int), new(big.Int), new(big.Int)}
	pos := 0
	perm := func() {
		for r := 0; r < 65; r++ {
			for j := 0; j < 3; j++ {
				st[j].Add(st[j], bigN(s.Ark[r][j])).Mod(st[j], q)
				if r < 4 || r >= 61 || j == 0 {
					st[j].Exp(st[j], big.NewInt(5), q)
				}
			}
			next := []*big.Int{new(big.Int), new(big.Int), new(big.Int)}
			for i := 0; i < 3; i++ {
				for j := 0; j < 3; j++ {
					next[i].Add(next[i], new(big.Int).Mul(bigN(s.Mds[i][j]), st[j]))
				}
				next[i].Mod(next[i], q)
			}
			st = next
		}
	}
	for _, x := range v {
		if pos == 2 {
			perm()
			pos = 0
		}
		st[1+pos].Add(st[1+pos], x).Mod(st[1+pos], q)
		pos++
	}
	perm()
	return st[1]
}
func archiveRoot(s *Shape, a *Assignment) string {
	u := make([]*big.Int, len(a.Public))
	for i, x := range a.Public {
		u[i] = bigN(x)
	}
	v := []*big.Int{big.NewInt(0x4152433232), big.NewInt(int64(a.Events)), nativeHash(s, u)}
	for _, x := range s.KeyLimbs {
		v = append(v, bigN(x))
	}
	root := nativeHash(s, v)
	for i, p := range a.Proofs {
		v = []*big.Int{big.NewInt(0x524f573232), root, big.NewInt(int64(i))}
		for j := 0; j < 26; j++ {
			v = append(v, bigN(a.Witness[(32+j)*s.Rows+i]))
		}
		cs := []string{p.A[0], p.A[1], p.B[0][0], p.B[0][1], p.B[1][0], p.B[1][1], p.C[0], p.C[1]}
		for _, x := range cs {
			z := bigN(x)
			for j := 0; j < 4; j++ {
				v = append(v, new(big.Int).SetUint64(z.Uint64()))
				z.Rsh(z, 64)
			}
		}
		root = nativeHash(s, v)
	}
	return root.String()
}

// Independent native implementation of the exact fixed-capacity FS transcript.
func fullChallenge(s *Shape, a *Assignment) string {
	v := []*big.Int{big.NewInt(0x46533233), big.NewInt(int64(s.Capacity))}
	for _, x := range a.Public {
		v = append(v, bigN(x))
	}
	for _, x := range s.KeyLimbs {
		v = append(v, bigN(x))
	}
	for i := 0; i < s.Capacity; i++ {
		j := i
		if j >= a.Events {
			j = 0
		}
		v = append(v, big.NewInt(int64(i)))
		for col := 0; col < 26; col++ {
			v = append(v, bigN(a.Witness[(32+col)*s.Rows+j]))
		}
		p := a.Proofs[j]
		for _, x := range []string{p.A[0], p.A[1], p.B[0][0], p.B[0][1], p.B[1][0], p.B[1][1], p.C[0], p.C[1]} {
			z := bigN(x)
			for k := 0; k < 4; k++ {
				v = append(v, new(big.Int).SetUint64(z.Uint64()))
				z.Rsh(z, 64)
			}
		}
	}
	return nativeHash(s, v).String()
}
func TestFullTranscriptMatchesRust(t *testing.T) {
	var s Shape
	var a Assignment
	d := filepath.Join("testdata", "transcript")
	readJ(filepath.Join(d, "shape.json"), &s)
	readJ(filepath.Join(d, "assignment.json"), &a)
	if fullChallenge(&s, &a) != a.Challenge {
		t.Fatal("native Rust/Go full transcript mismatch")
	}
	if archiveRoot(&s, &a) != a.Root {
		t.Fatal("archive hash mismatch")
	}
	old := a.Challenge
	a.Public[7] = new(big.Int).Add(bigN(a.Public[7]), big.NewInt(1)).String()
	if fullChallenge(&s, &a) == old {
		t.Fatal("context not bound")
	}
	readJ(filepath.Join(d, "assignment.json"), &a)
	a.Proofs[0].C[0] = new(big.Int).Add(bigN(a.Proofs[0].C[0]), big.NewInt(1)).String()
	if fullChallenge(&s, &a) == old {
		t.Fatal("proof point not bound")
	}
	readJ(filepath.Join(d, "assignment.json"), &a)
	a.Witness[32*s.Rows] = new(big.Int).Add(bigN(a.Witness[32*s.Rows]), big.NewInt(1)).String()
	if fullChallenge(&s, &a) == old {
		t.Fatal("statement not bound")
	}
}
