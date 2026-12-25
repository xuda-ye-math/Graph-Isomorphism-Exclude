module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairJob
public import Isomorphism.LogSquared.CoordinateRAM.PointPairDisplay
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixAccess
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAllowance

@[expose] public section

/-! # All chart operations and the dual incidence relation use one row order -/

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


namespace PointBoard
structure LocalCharts (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  matrix : MatrixActions Γ x
  pair : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    PairAt Δ (fun i => x (e i))

theorem LocalCharts.pull {x : α → PointBoard} (m : LocalCharts Γ x) {β : Type}
    {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    LocalCharts Δ (x ∘ e) := by
  refine ⟨MatrixActions.pull (x := x) m.matrix inc,?_⟩
  intro γ Ξ t b
  exact m.pair (e := e ∘ t) ⟨b.port ∘ inc.port,fun j i =>
    (b.value (inc.port j) i).trans (inc.value j (t i))⟩
end PointBoard

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))


open PointBoard PointBoard.Correction
include h hr in
theorem localCharts : LocalCharts Γ (fun i => (branch (y i) (r i)).board) := by
  refine ⟨localActions h r hr,?_⟩
  intro β Δ a inc j hj k m hk hm
  exact Branch.indexedPair (JobTape.selected (h.pull a inc) (fun i => r (a i)) (hr.weaken inc))
    (pairJob (h.pull a inc) (fun i => r (a i))) j hj hk hm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
