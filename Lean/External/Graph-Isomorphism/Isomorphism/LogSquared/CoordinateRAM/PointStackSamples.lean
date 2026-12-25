module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRestriction

@[expose] public section

/-! # Supply the actual samples at the native job -/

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


namespace JobTape
open PointBoard PointBoard.BranchPlan

variable {y : α → ChiefJob} (r : ∀ i, Index (y i)) (q : ∀ i, LinePair (y i) (r i))

theorem sampleSeeds (v : SampleChart.Views Γ r q) :
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  StackRead.Seeds (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i)) Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  unfold StackRead.Seeds
  refine ⟨v.source.congr fun i => ?_, v.target.congr fun i => ?_⟩
  · exact StackRead.restrictCode (y i).D.scalarBasis (SampleChart.nativeBasis (y i) (r i))
      (q i).1
  · exact StackRead.restrictCode (y i).D.scalarBasis (SampleChart.nativeBasis (y i) (r i))
      (q i).2

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
