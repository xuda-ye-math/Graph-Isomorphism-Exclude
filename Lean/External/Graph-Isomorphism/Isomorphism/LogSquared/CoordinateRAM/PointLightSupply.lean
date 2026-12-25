module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightAllowance
public import Isomorphism.LogSquared.CoordinateRAM.PointLightInputs
public import Isomorphism.LogSquared.CoordinateRAM.PointStackComplements

@[expose] public section

/-! # Supply all position data directly from a sampled chart -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))



include h hr in
theorem supplyLightBoard (g : PermList Γ (fun i => cutRows (y i) (r i)))
    (q : ∀ i, LinePair (y i) (r i))
    (t : PointBoard.CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board)) :
    StackRead.LightBoard Γ (fun i => (delivery (y i) (r i) (q i)).board) := by
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  have e := fun i => (a i).same
  have p := prepare h r hr e t.toLengths
  obtain ⟨c,s⟩ := rowColors h r hr g e
  exact ⟨supplyLightBudget h r e,p.tests,c,s,t,p.room⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
