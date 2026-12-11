package main

import (
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	blst "github.com/supranational/blst/bindings/go"
	"os"
	"path/filepath"
	"testing"
)

func TestDelegationBoundary(t *testing.T) {
	dir := t.TempDir()
	original, err := os.ReadFile("fixtures/t1-n4.bin")
	if err != nil {
		t.Fatal(err)
	}
	// Keep the real account signature and all receipt bytes. Replace one initial
	// checkpoint with another authentic curve point from the same archive.
	copy(original[48:96], original[96:144])
	h := sha256.Sum256(original)
	pin := hex.EncodeToString(h[:])
	pub, secret, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	accepted := append([]byte("ProofRelay/KZG-signed-handoffs/v1/accept\x00"), h[:]...)
	for name, data := range map[string][]byte{"bad": original, "signature": ed25519.Sign(secret, accepted), "pub": pub} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	if err := run([]string{"direct", pin, filepath.Join(dir, "signature"), filepath.Join(dir, "pub")}); err != nil {
		t.Fatal(err)
	}
	// Each original EIP-712 and BLS signature still authenticates. A client
	// checking just those signatures has no evidence for this predecessor.
	rows, err := decode(original)
	if err != nil {
		t.Fatal(err)
	}
	generator := blst.P2Generator().ToAffine()
	for _, r := range rows {
		for _, track := range r.tracks {
			if !blst.Fp12FinalVerify(blst.Fp12MillerLoop(track.key, r.idHash), blst.Fp12MillerLoop(generator, track.receipt)) {
				t.Fatal("original BLS receipt failed")
			}
		}
	}
	for _, method := range []string{"individual", "replay", "grouped", "fused"} {
		if err := run([]string{method, pin, filepath.Join(dir, "bad")}); err == nil {
			t.Fatalf("%s accepted an invalid transition", method)
		}
		if err := run([]string{method, pin, filepath.Join(dir, "signature")}); err == nil {
			t.Fatalf("%s accepted an endorsement", method)
		}
	}
}
