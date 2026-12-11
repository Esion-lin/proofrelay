package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestProofJobOutputIsolation(t *testing.T) {
	d := t.TempDir()
	a := filepath.Join(d, "a.bin")
	b := filepath.Join(d, "b.bin")
	if outputPaths([]proveJob{{Assignment: "x", Proof: a}, {Assignment: "y", Proof: b}}) != nil {
		t.Fatal("distinct outputs rejected")
	}
	if outputPaths([]proveJob{{Assignment: "x", Proof: a}, {Assignment: "y", Proof: viewPath(a)}}) == nil {
		t.Fatal("sidecar/output alias accepted")
	}
	if outputPaths(nil) == nil {
		t.Fatal("empty job list accepted")
	}
	if e := os.WriteFile(viewPath(a), []byte("existing output"), 0600); e != nil {
		t.Fatal(e)
	}
	if outputPaths([]proveJob{{Assignment: "x", Proof: a}}) == nil {
		t.Fatal("existing sidecar can be clobbered")
	}
	got, e := os.ReadFile(viewPath(a))
	if e != nil || string(got) != "existing output" {
		t.Fatal("preflight modified existing output")
	}
}
