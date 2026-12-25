module

public import Isomorphism.LogSquared.LeafRAM.SlotOther

@[expose] public section

/-! # One tensor product realizes all the displayed ambient operators

The one-dimensional layers are retained, so the product is an equality.
No choice of abstract tensor equivalence is required in the input. Its
conjugation rule below specifies the embedded operators on the input space.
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
open Module GI.RAM.First.Atom

variable (x : Root)

open GI.Vector.Coordinates.Decompose
open scoped TensorProduct

abbrev positions := x.chief.activeSlots ⊕ x.chief.otherSlots

abbrev factor (i : x.positions) := Fin (x.chief.refinement.dim i) → x.scalar

abbrev tensor := x.chief.refinement.system.decomposition

theorem exactProduct :
    (∏ a, x.width a) * (∏ j, x.otherWidth j) = x.delta := by
  have h := x.chief.refinement.system.dimensions
  simp only [finrank_pi,Fintype.card_fin,Fintype.prod_sum_type] at h
  exact h.symm

theorem embeddedUnit (a : x.chief.activeSlots) (r s : Fin (x.localSize a)) :
    ∃ T : End x.scalar x.last.child.V,
      T.restrictScalars (ZMod x.p) = x.embedded a r s ∧
      LinearEquiv.conjAlgEquiv x.scalar x.tensor.e T =
        slot x.scalar x.factor (.inl a) (Physical.baseUnit x.chief a r s) :=
  ⟨x.chief.refinement.algebra (.inl a) (Physical.baseUnit x.chief a r s),rfl,
    x.chief.refinement.system.decomposition_slot (.inl a) (Physical.baseUnit x.chief a r s)⟩

theorem acts (g : x.last.child.G) :
    ∃ c : x.scalarˣ, ∀ v, x.tensor.e (x.last.child.powerBase.representation.act g v) =
      (c : x.scalar) • x.tensor.motion.operator g (x.tensor.e v) :=
  x.tensor.acts g

theorem moves (g : x.last.child.G) (a : x.chief.activeSlots) :
    x.tensor.motion.π g (.inl a) = .inl (x.chief.activePerm g a) ∧
    x.movement g (x.chief.activeRank a) = x.chief.activeRank (x.chief.activePerm g a) := by
  refine ⟨rfl,?_⟩
  change x.chief.activeRank (x.chief.activePerm g (x.chief.activeRank.symm
    (x.chief.activeRank a))) = _
  rw [Equiv.symm_apply_apply]

theorem fixed (g : x.last.child.G) (j : x.chief.otherSlots) :
    x.tensor.motion.π g (.inr j) = .inr j := rfl

theorem otherUnit (j : x.chief.otherSlots)
    (T : End x.scalar (Fin (x.otherWidth j) → x.scalar)) :
    LinearEquiv.conjAlgEquiv x.scalar x.tensor.e (x.chief.nativeMap j.val T) =
      slot x.scalar x.factor (.inr j) T :=
  x.chief.refinement.system.decomposition_slot (.inr j) T

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
