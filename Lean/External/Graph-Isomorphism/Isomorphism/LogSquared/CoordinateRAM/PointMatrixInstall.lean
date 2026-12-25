module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixJob

@[expose] public section

/-! # Discharge the local matrix hypothesis of the marked row reader -/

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


theorem localMatrices : LocalMatrices := by
  intro α Γ y h r hr β Δ e inc k hk g hg v hv t
  have s := selected (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)
  have a := Branch.indexedTest s (matrixJob (h.pull e inc) (fun i => r (e i))) k hk hg hv t
  exact a.congr fun i => congrArg bit (propext
    (RowPoints.chart_ranked ((branch (y (e i)) (r (e i))).board.localChart (k i)) (g i) (v i) t))

theorem renderLight (p : ChildReaders) : JobTape.ReadsObserved :=
  renderChildren localMatrices p

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
