module

public import GIReduce.LogSquared.Coordinates.SlotDescent

@[expose] public section

/-! # A reproducible fourth power on the whole automorphism image -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module GI.Vector.Coordinates
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P] [Nontrivial N.V]

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open scoped _root_.Classical in
def measuredFourth :
    Normalized N.powerBase.K (C.movingAut i).range (Frame.FourthPower.Space N.powerBase.K
      (C.movingSpace i)) :=
  (Normalized.ofProjective (measuredImage C i (C.movingAut i) le_rfl)).onFourth

theorem fourth_at (g : C.slotFix i) (hg : C.movingAut i g ≠ 1) :
    (measuredFourth C i).act ((C.movingAut i).rangeRestrict g) =
      fourth N.powerBase.K (action C i g) := by
  classical
  have hn : (C.movingAut i).rangeRestrict g ≠ 1 := fun h => hg (congrArg Subtype.val h)
  change fourth N.powerBase.K (Normalized.identityLift
    (measuredImage C i (C.movingAut i) le_rfl) ((C.movingAut i).rangeRestrict g)) = _
  rw [Normalized.identityLift, ite_eq_right hn, image_at]

theorem measuredFourth_factor (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, (measuredFourth C i).act ((C.movingAut i).rangeRestrict g) v =
      (c : N.powerBase.K) • fourth N.powerBase.K ((C.fixedAction i).act g) v := by
  classical
  obtain ⟨a,ha⟩ := Normalized.identityLift_eq (measuredImage C i (C.movingAut i) le_rfl)
    ((C.movingAut i).rangeRestrict g)
  obtain ⟨b,hb⟩ := measured_factor C i (C.movingAut i) le_rfl g
  refine ⟨(a*b)^4,Normalized.fourth_scale _ _ (a*b) ?_⟩
  intro v
  exact (ha v).trans (by rw [hb,Units.val_mul,mul_smul])

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
