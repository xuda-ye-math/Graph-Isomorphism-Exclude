module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Outer
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.PrimitivePrice

@[expose] public section

/-!
# Deterministic visible table reduction over an arbitrary cover

The class parameter applies only to the visible group. Neither the
invisible kernel nor the ambient group needs to belong to that class.
Ordinary solutions are returned only under the full-cell hypotheses.
The per-call degree and bit prices are uniform. Local work and request
multiplicity use the quartic and square scales, respectively.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Tables GI.Bound

def seed (op : ℕ) : Rates where
  operation := op
  auxiliary := ⟨0,0⟩
  localPrice := ⟨⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def power (op : ℕ) :=
  let e := primitivePower (seed op)
  outer (seed op) e e

def publicRates (op d : ℕ) := rates op (power op) d
def base (op : ℕ) := publicRates op 5
def time (op : ℕ) := work op (power op)
def count (op : ℕ) := calls op (power op)

theorem rate_eq (r : Rates) (a d : ℕ) :
    rates (internalRates r d).operation (outer (internalRates r d) a a) d =
      rates r.operation (outer r a a) d := by
  have ho : (internalRates r d).operation = r.operation := rfl
  simp only [outer,exponent,ho]

def assemble (r : Rates) {d : ℕ} (hd : 5 ≤ d) :
    MatchProvider (rates r.operation (outer r (primitivePower r) (primitivePower r)) d) d := by
  rw [← rate_eq r (primitivePower r) d]
  exact general (service r hd)

def provider (op : ℕ) {d : ℕ} (hd : 5 ≤ d) : MatchProvider (publicRates op d) d :=
  assemble (seed op) hd

theorem bits (op d : ℕ) : (publicRates op d).localPrice.bits = ⟨0,13⟩ := rfl

end GI.Vector.Homogeneous.Terminal.Row
