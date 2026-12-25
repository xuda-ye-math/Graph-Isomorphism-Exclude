module

public import GIReduce.LogSquared.Coordinates.SlotLift
public import GIReduce.LogSquared.Coordinates.Transversal

@[expose] public section

/-! # Projective representatives chosen by elimination in the displayed algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

namespace SlotFrame

def action (g : C.slotFix i) : C.movingSpace i ≃ₗ[N.powerBase.K] C.movingSpace i :=
  LinearEquiv.ofBijective (lift C i g) (by
    obtain ⟨c,hc⟩ := proportional C i g
    constructor
    · intro x y he
      rw [hc,hc] at he
      exact ((C.fixedAction i).act g).injective (smul_right_injective _ c.ne_zero he)
    intro y
    obtain ⟨x,hx⟩ := ((C.fixedAction i).act g).surjective ((c : N.powerBase.K)⁻¹ • y)
    exact ⟨x,by rw [hc,hx,smul_inv_smul₀ c.ne_zero]⟩)

theorem compare (main : GI.CFSG) (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      action C i (firstLift C i ((C.movingAut i).rangeRestrict g)) v =
        (c : N.powerBase.K) • (C.fixedAction i).act g v := by
  obtain ⟨a,ha⟩ := proportional C i (firstLift C i ((C.movingAut i).rangeRestrict g))
  obtain ⟨b,hb⟩ := Normalized.proportional (C.fixedAction i) (C.movingAut i).rangeRestrict
    (C.movingKernel i (C.movingAut i) le_rfl)
    (firstLift_right C i main ((C.movingAut i).rangeRestrict g))
  refine ⟨a*b,fun v => ?_⟩
  exact (ha v).trans (by rw [hb,Units.val_mul,mul_smul])

def projective (main : GI.CFSG) :
    ProjectiveRight N.powerBase.K (C.movingAut i).range (C.movingSpace i) where
  act x := action C i (firstLift C i x)
  act_mul x y := by
    let g := firstLift C i x
    let h := firstLift C i y
    obtain ⟨a,ha⟩ := compare C i main (g*h)
    rw [map_mul,firstLift_right C i main x,firstLift_right C i main y] at ha
    obtain ⟨b,hb⟩ := (C.fixedAction i).act_mul g h
    obtain ⟨c,hc⟩ := proportional C i g
    obtain ⟨d,hd⟩ := proportional C i h
    refine ⟨(a*b)*(d*c)⁻¹,fun v => ?_⟩
    change action C i (firstLift C i (x*y)) v = _ • lift C i h (lift C i g v)
    refine (ha v).trans ((congrArg ((a : N.powerBase.K) • ·) (hb v)).trans ?_)
    rw [hd,hc,map_smul,← mul_smul,← mul_smul,← Units.val_mul,
      ← Units.val_mul,← mul_smul,← Units.val_mul,mul_assoc _ d c,inv_mul_cancel_right]

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
