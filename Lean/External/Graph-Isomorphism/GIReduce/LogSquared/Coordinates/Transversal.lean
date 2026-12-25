module

public import GIReduce.LogSquared.Coordinates.FirstLift

@[expose] public section

/-! # Equality of projected automorphisms and the ordered first occurrence -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

open GI.Position.Batches

omit [DecidableEq P] [Nontrivial N.V] in
theorem matchesAut (x g : C.slotFix i) :
    agrees C i ((C.movingAut i).rangeRestrict g) x = true ↔
    (cosets (C.movingAut i).ker).act (QuotientGroup.mk 1) x =
      (cosets (C.movingAut i).ker).act (QuotientGroup.mk 1) g := by
  rw [agrees_iff,cosets_iff,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact Subtype.ext_iff

theorem orderedLift (main : GI.CFSG) (a : (C.movingAut i).range) :
    (candidates C i).find? (agrees C i a) = some (firstLift C i a) := by
  obtain ⟨g,hg⟩ := a.property
  obtain ⟨r,hr,he⟩ := (WordImage.spec (C.movingAut i) (C.activeTest i)
    (image_test C i) (C.activeGenerators i) (imageCap C i)
    (C.activeGenerators_top i) (image_bound C i main)).2 g
  unfold firstLift
  cases h : (candidates C i).find? (agrees C i a) with
  | none => exact (List.find?_eq_none.mp h r hr
      ((agrees_iff C i a r).mpr (Subtype.ext (he.trans hg)))).elim
  | some z => rfl

end GI.LogSquared.Coordinates.Native
end
