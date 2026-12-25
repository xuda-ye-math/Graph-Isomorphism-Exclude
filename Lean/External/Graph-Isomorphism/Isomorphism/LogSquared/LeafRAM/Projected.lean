module

public import Isomorphism.LogSquared.LeafRAM.Layout

@[expose] public section

/-! # The joint projection stays injective after serialization -/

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
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

theorem recoverField {n : ℕ} (f : Fin n → Bits) (j : Fin n) :
    Fields.read (fields (List.ofFn f)) j.val = f j := by
  have hj : j.val < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact j.isLt
  rw [Fields.read_fields _ _ hj,List.getElem_ofFn]

def coordinates (y : ChiefJob) (v : y.N.Fourth) :=
  fields (List.ofFn fun i : Index y =>
    SampleChart.encode y i ((rowProjection y i).q v))

theorem encode_inj (y : ChiefJob) (i : Index y) : Function.Injective (SampleChart.encode y i) :=
  Codec.nat.list.injective.comp (Affine.values_injective
    (Coordinates.fromBasis (SampleChart.towerBasis y i)))

theorem total (y : ChiefJob) : Function.Injective (coordinates y) := by
  intro v w e
  apply y.N.fourthExtension.injective
  apply (CoordinatePlay.family y).joint
  funext a
  obtain ⟨i,rfl⟩ := (atRow y).surjective a
  have hit := congrArg (fun l => Fields.read l i.val) e
  change Fields.read (coordinates y v) i.val = Fields.read (coordinates y w) i.val at hit
  unfold coordinates at hit
  rw [recoverField,recoverField] at hit
  exact encode_inj y i hit

end GI.LogSquared.Wide.Wire.LeafPlay
end
