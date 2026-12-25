module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightComparison

@[expose] public section

/-! # Full fiber equality from concrete orbit navigation and letter tags -/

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
open PositionTape

theorem allColors {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (u : PermList Γ (fun i => cutRows (y i) (r i))) :
    PointBoard.CutRow.SameColors Γ (fun i => (branch (y i) (r i)).board) := by
  apply PositionTape.Branch.allColors (selected h r hr) (colors h r hr)
  intro β Δ e inc a ha
  have t : PermList Δ (fun i => cutRows (y (e i)) (r (e i))) := Word.weaken u inc
  with_reducible_and_instances
    exact (navigation (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)
      a ha t).1

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
