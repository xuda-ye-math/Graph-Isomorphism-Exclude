module

public import GIReduce.LogSquared.Coordinates.RowIndex
public import GIReduce.LogSquared.Coordinates.WholeIndex

@[expose] public section

/-!
# Counting all surviving positions before the scalar comparison
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)


abbrev Blocks := R.Light ⊕ Whole C c main O
abbrev Positions := R.Blocks c main O ⊕ R.Points

def underlying : R.Blocks c main O ↪ C.activeSlots where
  toFun := Sum.elim R.lightIn Subtype.val
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (R.lightIn.injective h)
    · exact (y.property.1 (show compress C y.val from
        (show x.val.val = y.val from h) ▸ x.property)).elim
    · exact (x.property.1 (show compress C x.val from
        (show y.val.val = x.val from h.symm) ▸ y.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h)

def weight : R.Positions c main O → ℕ
  | .inl (.inl j) => R.lightWidth j
  | .inl (.inr i) => localWeight C O (localKind C c main O i)
  | .inr _ => 1

variable [Fintype (Whole C c main O)]

theorem capacity : Fintype.card (R.Positions c main O) ≤ Cutoff.slots N.action.weight := by
  rw [Fintype.card_sum]
  exact Cutoff.capacity (count (R.underlying c main O)) R.points

theorem total_weight :
    (∑ x, R.weight c main O x) =
      R.mass + ∑ i : Whole C c main O, localWeight C O (localKind C c main O i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [weight,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,mass]
  omega

omit [Nontrivial N.V] [DecidableEq P] [Fintype (Whole C c main O)] in
theorem one_light (m : ℕ) : 1 < Cutoff.threshold m := by
  have hl := Nat.le_pow_clog (by decide : 1 < 2) (Cutoff.slots m + 2)
  have hs : 64 ≤ Cutoff.slots m := le_max_left _ _
  by_contra! h
  have := hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  omega

omit [Fintype (Whole C c main O)] in
theorem heavy {x : R.Positions c main O}
    (h : Cutoff.threshold N.action.weight ≤ R.weight c main O x) :
    ∃ i : Whole C c main O, x = Sum.inl (Sum.inr i) := by
  rcases x with (j|i)|k
  · exact (not_lt.mpr h (R.light j)).elim
  · exact ⟨i,rfl⟩
  · exact (not_lt.mpr h (one_light N.action.weight)).elim
end Row

end Native
end

end GI.LogSquared.Coordinates

