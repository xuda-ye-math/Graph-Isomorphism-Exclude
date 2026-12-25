module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMove

@[expose] public section

/-! # Expose the tensor action on the projected ambient group of the scanned branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape


def ambientBoard (y : ChiefJob) (r : Index y) : PointBoard :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.board y.D y.covers y.main (atRow y r) (slots y)

def ambientOperator (y : ChiefJob) (r : Index y) :
    Tape.Element (ambientBoard y r) → rowSpace y r → rowSpace y r := by
  unfold ambientBoard rowSpace family
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  with_reducible_and_instances exact Tape.tensorMove y.D y.covers y.main (atRow y r) (slots y)

def ReadsTensor : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    PermList Γ (fun i => cutRows (y i) (r i)) →
    ∀ g : ∀ i, Tape.Element (ambientBoard (y i) (r i)),
      AmbientView Γ (fun i => ambientBoard (y i) (r i)) g →
    ∀ v : ∀ i, rowSpace (y i) (r i),
      Word Γ (fun i => SampleChart.encode (y i) (r i) (v i)) →
      Word Γ (fun i => SampleChart.encode (y i) (r i)
        (ambientOperator (y i) (r i) (g i) (v i)))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
