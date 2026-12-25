module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepReindex
public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeIndexed

@[expose] public section

/-! # Read the whole block at each requested cell -/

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


open SampleChart
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2600000 in
theorem readWhole : WholeCells := by
  intro α Γ y h i hi z
  unfold ReadAt
  intro ha k hk r hr s hs
  have hz : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (z b).val) := by
    obtain ⟨j,hj,he⟩ := ha
    refine ⟨j,hj,fun b => (he b).trans ?_⟩
    exact Tape.whole_eq (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (z b)
  obtain ⟨g,hg,eq⟩ := wholeLift h i z hz k hk
  have ht := copyTable h (fun b => (z b).val) hz g hg
  refine cellByIndex h i hi (fun b => .inr (z b)) ha k
    (fun b => (z b).val)
    (fun b => Tape.whole_eq (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (z b))
    (fun b => copyOp (y b) (z b).val (g b)) ht ?_ r s hr hs
  intro b
  exact whole_index (y b) (i b) (z b) (k b) (g b) (eq b)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
