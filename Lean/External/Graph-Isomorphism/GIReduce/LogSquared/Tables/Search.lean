module

public import GIReduce.LogSquared.Tables.Frames

@[expose] public section

/-!
# A complete test of all linear frames

Test the stabilizer on a list of the split group. Inverse membership
is automatic for stabilizers. A rejection certificate excludes every
basis, both orientations and every small dimension.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

namespace Frame

variable (τ : RightAction SL(m,F) (Fin n)) (i : Fin n) (z : Frame F m)

def fits : Prop :=
  (τ.comap z.change.toMonoidHom).stabilizer i ≤ parabolic F z.left z.rest

def residual := τ.comap (z.change.toMonoidHom.comp (pad z.left))

variable [DecidableEq F] (s : CoverTable F)

def test : Bool :=
  (splitList s z.left z.rest).elements.all (fun g =>
    decide (τ.act i (z.change g) = i → ∀ u v, g.val (.inl u) (.inr v) = 0))

theorem test_iff : test τ i z s = true ↔ fits τ i z := by
  rw [test,List.all_eq_true]
  simp only [decide_eq_true_eq]
  let S := (τ.comap z.change.toMonoidHom).stabilizer i
  constructor
  · intro h g hg
    exact ⟨h _ ((splitList s _ _).all g) hg,h _ ((splitList s _ _).all g⁻¹) (S.inv_mem hg)⟩
  intro h g _ hg
  exact (h (show g ∈ S from hg)).1

def search := (frames s m).find? (fun y => test τ i y s)

theorem success (h : search τ i s = some z) : fits τ i z :=
  (test_iff τ i z s).mp (List.find?_some (p := fun y => test τ i y s) (a := z) h)

theorem miss (h : search τ i s = none) : ¬ fits τ i z :=
  mt (test_iff τ i z s).mpr (List.find?_eq_none.mp h z (all z s))

variable [Finite F]

def use (h : fits τ i z) (hr : 4 ≤ r) (hw : (Nat.card F^m)^2 ≤ B)
    (C : Refinement (residual τ z) i B (((residual τ z).stabilizer i).index^r)) :
    Refinement τ i B ((τ.stabilizer i).index^r) :=
  descend s (specialList s m) τ i z.change.toMonoidHom z.change.surjective z.1.property.2 hr
    (by rw [z.sum]; exact hw) h C

omit [DecidableEq F] in
theorem shrinks (h : fits τ i z) :
    ((residual τ z).stabilizer i).index < (τ.stabilizer i).index :=
  smaller τ i z.change.toMonoidHom z.change.surjective z.1.property.1
    (z.1.property.1.trans_le z.1.property.2) h

end Frame
end GI.LogSquared.Star.Linear
