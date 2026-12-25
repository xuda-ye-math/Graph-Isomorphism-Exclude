module

public import GIE.Positions.Select
public import GIE.Positions.Elementary

@[expose] public section

/-! # Transport local constraints to the action on the displayed tensor -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

abbrev axes (a : x.positions) : End x.scalar (x.factor a) :=
  match a with
  | .inl i => active x i
  | .inr _ => 1

def Restricts (a : x.positions) (g : x.last.child.G) : Prop :=
  ∃ c : x.scalarˣ, ∀ v : ∀ j, x.factor j,
    axes x a (x.tensor.motion.move g v a) = (c : x.scalar) • axes x a (v a)

theorem turn (i : x.chief.activeSlots) (g : x.chief.slotFix i)
    (h : ∃ c : x.scalarˣ, ∀ v, active x i ((x.chief.fixedAction i).act g v) =
        (c : x.scalar) • active x i v) : Restricts x (.inl i) g.val := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := x.chief.sameLift g.val i
  refine ⟨b⁻¹ * c,fun v => ?_⟩
  let u : ∀ j, x.chief.movingSpace j := fun j => v (.inl j)
  have t := hc (u i)
  change active x i (x.chief.movingSystem.atSlot i g (u i)) = _ at t
  erw [x.chief.movingSystem.atSlot_apply i g u] at t
  change active x i (x.chief.movingSystem.lift g.val i (u (x.chief.activePerm g.val i))) = _ at t
  erw [hb,map_smul] at t
  rw [Units.val_mul,mul_smul]
  change active x i (x.chief.refinement.moving.lift g.val i (u (x.chief.activePerm g.val i))) =
    (b⁻¹ : x.scalarˣ).val • (c : x.scalar) • active x i (u i)
  rw [← t,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem still (i : x.chief.otherSlots) (g : x.last.child.G)
    (h : ∃ c : x.scalarˣ, ∀ v, x.chief.nativeSystem.lift g i.val v = (c : x.scalar) • v) :
    Restricts x (.inr i) g := by
  have e : ∃ b : x.scalarˣ, ∀ v, x.chief.refinement.system.lift g (.inr i) v =
      (b : x.scalar) • x.chief.nativeSystem.lift g i.val v := by
    apply Decompose.scalar
    intro A
    apply x.chief.nativeSystem.hi i.val
    exact (x.chief.refinement.system.realizes g (.inr i) A).trans
      (x.chief.nativeSystem.realizes g i.val A).symm
  obtain ⟨b,hb⟩ := e
  obtain ⟨c,hc⟩ := h
  refine ⟨b*c,fun v => ?_⟩
  rw [Units.val_mul,mul_smul]
  exact (hb _).trans (congrArg ((b : x.scalar) • ·) (hc _))

end GIE.Positions
