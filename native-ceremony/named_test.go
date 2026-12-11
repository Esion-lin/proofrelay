package main

import (
	"encoding/hex"
	"encoding/json"
	blst "github.com/supranational/blst/bindings/go"
	"os"
	"strings"
	"testing"
)

// This historical contributor published BLS receipts but no account signature.
// The two native relations hold; the full timing-cohort policy stays ineligible.
func TestDocumentedVehicleContribution(t *testing.T) {
	var data struct {
		Index             int
		Identity, Account string
		Tracks            []struct{ Old, New, Key, Receipt string }
	}
	raw, err := os.ReadFile("vehicle.json")
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(raw, &data); err != nil {
		t.Fatal(err)
	}
	if data.Index != 83337 || data.Account != "" || len(data.Tracks) != 4 {
		t.Fatal("unexpected receipt policy")
	}
	unpack := func(s string) []byte {
		v, e := hex.DecodeString(strings.TrimPrefix(s, "0x"))
		if e != nil {
			t.Fatal(e)
		}
		return v
	}
	r := row{idHash: blst.HashToG1([]byte(data.Identity), []byte(dst)).ToAffine()}
	var keys [4][]byte
	for j, v := range data.Tracks {
		p, e := g1(unpack(v.Old))
		if e != nil {
			t.Fatal(e)
		}
		q, e := g1(unpack(v.New))
		if e != nil {
			t.Fatal(e)
		}
		keys[j] = unpack(v.Key)
		y, e := g2(keys[j])
		if e != nil {
			t.Fatal(e)
		}
		s, e := g1(unpack(v.Receipt))
		if e != nil {
			t.Fatal(e)
		}
		r.tracks[j] = entry{p, q, s, y}
	}
	if !individual([]row{r}) {
		t.Fatal("native historical evidence disagrees")
	}
	if signedKeys(unpack(strings.TrimPrefix(data.Identity, "eth|")), make([]byte, 65), keys) {
		t.Fatal("missing account authorization")
	}
}
