module

public import Isomorphism.LogSquared.LeafRAM.SlotCover

@[expose] public section

/-! # Meaning of the two matrix lists

The lifts of the stabilizer normalize the projective action. The lifts of
the upper group give representatives of the simple factor itself. Both
refer to the same basis. A different scalar on every lift is permitted.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

namespace Root
open Module

variable (x : Root) (a : x.chief.activeSlots)

/-- The `entry` arrays used in `slotMatrix` are the matrices of
invertible representatives in the displayed basis. -/
theorem entry_matrix (g : x.chief.slotFix a) :
    SlotFrame.entry x.chief a g = LinearMap.toMatrix
      (SlotFrame.display x.chief a) (SlotFrame.display x.chief a)
      (SlotFrame.action x.chief a g).toLinearMap := by
  ext r s
  rw [SlotFrame.entry,LinearMap.toMatrixAlgEquiv_apply,LinearMap.toMatrix_apply]
  rfl

theorem inner_matrix (g : x.high a) :
    ∃ c : x.scalarˣ, ∀ v,
      SlotFrame.action x.chief a (x.chief.upperFix a g) v =
      (c : x.scalar) • (x.chief.movingAction a).act
        (x.slotIso a ((x.slotCover a).project (x.renumber a g))) v := by
  rw [x.slotLabel]
  obtain ⟨u,hu⟩ := SlotFrame.proportional x.chief a (x.chief.upperFix a g)
  obtain ⟨w,hw⟩ := x.chief.fixedInner a g
  refine ⟨u*w,fun v => ?_⟩
  exact (hu v).trans (by rw [hw,Units.val_mul,mul_smul])

structure SlotSpec : Prop where
  width_eq : x.localSize a = x.width a
  positive : 2 ≤ x.width a
  stabilizer : listGroup (x.keepers a) = ⊤
  numerator : (x.slotCover a).generators.map (x.slotCover a).group.subtype =
    (x.innerList a).map (x.onPoints a)
  denominator : (x.slotCover a).relations.map (x.slotCover a).group.subtype =
    x.kernelList a
  matrices : ∀ g, SlotFrame.entry x.chief a g = LinearMap.toMatrix
    (SlotFrame.display x.chief a) (SlotFrame.display x.chief a)
    (SlotFrame.action x.chief a g).toLinearMap
  projective : ∀ g, ∃ c : x.scalarˣ, ∀ v,
    SlotFrame.action x.chief a g v = (c : x.scalar) • (x.chief.fixedAction a).act g v
  inner : ∀ g, ∃ c : x.scalarˣ, ∀ v,
    SlotFrame.action x.chief a (x.chief.upperFix a g) v =
    (c : x.scalar) • (x.chief.movingAction a).act
      (x.slotIso a ((x.slotCover a).project (x.renumber a g))) v
  spans : Submodule.span x.scalar (Set.range fun t =>
    ((x.chief.movingAction a).act t).toLinearMap) = ⊤
  faithful : ∀ t, (∃ c : x.scalarˣ, ∀ v,
    (x.chief.movingAction a).act t v = (c : x.scalar) • v) → t = 1
  kernel : ∀ g, g ∈ (ProjectiveImage.image (x.chief.fixedAction a)).ker ↔
    x.chief.movingAut a g = 1

theorem verified : x.SlotSpec a :=
  ⟨SlotFrame.dim x.chief a,(x.chief.refinement_degree a).1,
    x.chief.activeGenerators_top a,x.generator_word a,x.relation_word a,
    x.entry_matrix a,SlotFrame.proportional x.chief a,x.inner_matrix a,
    x.chief.movingFull a,x.chief.movingFaithful a,x.chief.fixed_iff a⟩

theorem tensors :
    ∃ (P : Program) (b : ℕ), ∀ x : Root,
      RunsIn P x.packet x.withSlots ((x.packet.length+2)^b) ∧
      x.chief.activeRows.Nodup ∧
      (∀ a, a ∈ x.chief.activeRows ∧ x.SlotSpec a) ∧
      ∏ a, x.width a ≤ x.delta := by
  obtain ⟨P,b,run⟩ := tableProgram
  exact ⟨P,b,fun x => ⟨run x,x.chief.activeRows_spec.nodup,
    fun a => ⟨x.chief.activeRows_spec.full a,x.verified a⟩,x.dimensions.2.2.2⟩⟩

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
