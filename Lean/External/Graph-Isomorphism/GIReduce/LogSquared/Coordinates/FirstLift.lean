module

public import GIReduce.LogSquared.Coordinates.SmallAut

@[expose] public section

/-! # The first short word with the specified automorphism on a listed slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

def candidates := WordImage.representatives (C.movingAut i) (C.activeTest i)
  (image_test C i) (C.activeGenerators i) (imageCap C i)

def agrees (a : (C.movingAut i).range) (g : C.slotFix i) : Bool :=
  let _ := C.factorEq i
  (table C i).rows.all fun x => decide (C.movingAut i g x = a.val x)

omit [Nontrivial N.V] [DecidableEq P] in
theorem agrees_iff (a : (C.movingAut i).range) (g : C.slotFix i) :
    agrees C i a g = true ↔ (C.movingAut i).rangeRestrict g = a := by
  let _ := C.factorEq i
  simp only [agrees,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact Subtype.ext (MulEquiv.ext fun x => h x ((table C i).all x))
  intro h x _
  exact DFunLike.congr_fun (congrArg Subtype.val h) x

def firstLift (a : (C.movingAut i).range) :=
  ((candidates C i).find? (agrees C i a)).getD 1

theorem candidates_short (main : GI.CFSG) : (candidates C i).length ≤ imageCap C i :=
  (WordImage.spec (C.movingAut i) (C.activeTest i) (image_test C i) (C.activeGenerators i)
    (imageCap C i) (C.activeGenerators_top i) (image_bound C i main)).1

theorem firstLift_right (main : GI.CFSG) :
    Function.RightInverse (firstLift C i) (C.movingAut i).rangeRestrict := by
  intro a
  obtain ⟨g,hg⟩ := a.property
  obtain ⟨r,hr,he⟩ := (WordImage.spec (C.movingAut i) (C.activeTest i)
    (image_test C i) (C.activeGenerators i) (imageCap C i)
    (C.activeGenerators_top i) (image_bound C i main)).2 g
  unfold firstLift
  cases h : (candidates C i).find? (agrees C i a) with
  | none => exact (List.find?_eq_none.mp h r hr
      ((agrees_iff C i a r).mpr (Subtype.ext (he.trans hg)))).elim
  | some z => exact (agrees_iff C i a z).mp (List.find?_some h)

end GI.LogSquared.Coordinates.Native
end
