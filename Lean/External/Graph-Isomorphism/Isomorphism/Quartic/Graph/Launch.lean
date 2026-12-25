module

public import Isomorphism.Quartic.Graph.Prepared

@[expose] public section

/-!
# Prepending the actual radical launch

The local polynomial bound comes from the reserve already charged
inside the primitive expansion. The launch itself issues no calls.
The traversal returns exactly the pre-restoration answer expected by
the existing adjusted-table wrapper.
-/

noncomputable section

namespace GI.Quartic.Table.PreparedBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Quartic GI.Tables

def program (deg : ℕ) (r : Rates) (body : Block) : Block :=
  .seq (.basic (Launch.program deg r)) body

variable {deg k : ℕ} {r : Rates} (B : PreparedBlock deg k r)

def factor :=
  1 + Launch.coefficient deg r * (2 * 16 ^ 28) ^ Launch.exponent deg r +
    B.A * (2 * 16 ^ 28) ^ B.b

def power := 28 * max (Launch.exponent deg r) B.b

private theorem scaled {D N n K : ℕ} (h : n ≤ D * N ^ 28) (hn : 0 < N)
    (A e : ℕ) (he : e ≤ K) : A * n ^ e ≤ A * D ^ e * N ^ (28 * K) := by
  rw [Nat.mul_assoc, Nat.pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left h _)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos hn) he)

theorem price {N n : ℕ} (hn : 0 < N) (h : n ≤ (2 * 16 ^ 28) * N ^ 28) :
    1 + Launch.coefficient deg r * n ^ Launch.exponent deg r + B.A * n ^ B.b ≤
      B.factor * N ^ B.power := by
  rw [factor, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.pow_pos hn)
    (scaled h hn _ _ (le_max_left _ _))) (scaled h hn _ _ (le_max_right _ _))

def adjusted : AdjustedBlock deg k (primitive r) where
  code := program deg r B.code
  A := B.factor
  b := B.power
  run := by
    intro d hd w h hf f hv x hx D s hs ht saved hw
    refine ⟨(visit r hd x).run f, visit_compact r hd x f, visit_restore r hd x f, ?_⟩
    have start := Layers.Quartic.prepare_run hd x deg r s hs ht hw
    have body := B.run d hd w h hf f hv x hx s hs ht saved
    rw [visit_requests] at body
    exact (LocalRun.after start body).mono (B.price (positive hd f x) (reserve_bound hd f x hx))

theorem adjusted_code : B.adjusted.code = program deg r B.code := rfl

end GI.Quartic.Table.PreparedBlock
