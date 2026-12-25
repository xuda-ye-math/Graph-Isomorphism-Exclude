module

public import Isomorphism.Rooted.Run
public import Isomorphism.Rooted.Bounds.Entry

@[expose] public section

/-!
# Uniform price of a rooted comparison

The layer bound is evaluated on the same cap in every round. The old
and new graph data both fit this cap, so the number of layers only
multiplies the single-round polynomial.
-/

namespace GI.Graph.Rooted.Engine

open RAM.Formula

variable {deg : ℕ}

def roundFee (E : Engine deg) (n : ℕ) :=
  E.equal.fee (Pair.cap n) + E.color.fee (Pair.cap n) + E.edge.fee (Pair.cap n) +
    E.next.fee (Pair.cap n) + 6

def totalFee (E : Engine deg) (n : ℕ) :=
  1024*(n+2)^6 + E.start.fee (Pair.cap n) + (n*(E.roundFee n+1)+1) +
    E.finish.fee (Pair.cap n) + 3

private theorem shifted_power (k : ℕ) : Poly (fun n => (n+2)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Poly.const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul (Poly.input.add (Poly.const 2))

theorem cap_poly : Poly Pair.cap := by
  have bits := (Poly.const 409600).mul (shifted_power 12)
  have size := Poly.input.add Poly.input
  exact ((bits.add (size.mul size)).add ((Poly.const 4).mul Poly.input)).add (Poly.const 32)

theorem roundFee_poly (E : Engine deg) : Poly E.roundFee := by
  have first := E.equal.poly.comp cap_poly
  have next := E.color.poly.comp cap_poly
  have last := E.edge.poly.comp cap_poly
  exact (((first.add next).add last).add (E.next.poly.comp cap_poly)).add (Poly.const 6)

theorem totalFee_poly (E : Engine deg) : Poly E.totalFee := by
  have load := (Poly.const 1024).mul (shifted_power 6)
  have setup := load.add (E.start.poly.comp cap_poly)
  have body := (Poly.input.mul (E.roundFee_poly.add (Poly.const 1))).add (Poly.const 1)
  exact ((setup.add body).add (E.finish.poly.comp cap_poly)).add (Poly.const 3)

theorem totalFee_bound (E : Engine deg) :
    ∃ A k : ℕ, ∀ n, E.totalFee n ≤ A*(n+2)^k := by
  obtain ⟨A,k,le⟩ := E.totalFee_poly
  exact ⟨A,k,fun n => (le n).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k))⟩

end GI.Graph.Rooted.Engine
