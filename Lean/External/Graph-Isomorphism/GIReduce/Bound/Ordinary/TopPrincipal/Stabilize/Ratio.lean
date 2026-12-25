module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Action

@[expose] public section

/-!
# Scalar ratios from the first nonzero coordinate

No enumeration of field elements is needed. The denominator is
selected by a single pass through the coordinate list.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open Module

variable {n : ℕ} {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    (e : Basis (Fin n) F V) (v w : V)

def pivot := (List.finRange n).find? fun i => decide (e.repr v i ≠ 0)

theorem pivot_none : pivot e v = none ↔ v = 0 := by
  constructor
  · intro h
    apply e.repr.injective
    ext i
    have hz := List.find?_eq_none.mp h i (List.mem_finRange i)
    simpa only [map_zero,Finsupp.zero_apply,decide_eq_true_eq,ne_eq,not_not] using hz
  rintro rfl
  simp [pivot]

def ratio :=
  match pivot e v with
  | none => 0
  | some i => e.repr w i / e.repr v i

theorem ratio_smul (h : v ≠ 0) (c : F) : ratio e v (c • v) = c := by
  rw [ratio]
  cases he : pivot e v with
  | none => exact (h ((pivot_none e v).mp he)).elim
  | some i =>
    unfold pivot at he
    have hi := List.find?_some he
    rw [decide_eq_true_eq] at hi
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_div_cancel_right₀ c hi]

end GI.Vector.Affine.Frame.Coordinate
