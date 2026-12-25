module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartJob

@[expose] public section

/-! # Read full action graphs on a named heavy site -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

def MatrixActions (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k : ∀ i, Heavy (x (e i)).A (x (e i)).w (x (e i)).u,
      Num Δ (fun i => ((x (e i)).numberAt (k i).val).val) →
    ∀ g : ∀ i, ((x (e i)).localChart (k i)).G,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).elements (g i)) →
    ∀ v : ∀ i, ((x (e i)).localChart (k i)).I → ((x (e i)).localChart (k i)).F,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).vectors (v i)) →
    ∀ w : ∀ i, ((x (e i)).localChart (k i)).I → ((x (e i)).localChart (k i)).F,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).vectors (w i)) →
    ∀ y : ∀ i, ((x (e i)).localChart (k i)).I → ((x (e i)).localChart (k i)).F,
      Num Δ (fun i => Roster.rank ((x (e i)).localChart (k i)).vectors (y i)) →
    ∀ op : ModelPlay.Question, Num Δ (fun i =>
      bit (ModelPlay.actionTest (((x (e i)).localChart (k i)).matrix (g i)).val
        (v i) (w i) (y i) op))

theorem MatrixActions.fixed (a : MatrixActions Γ x) : MatrixTests Γ x := by
  intro β Δ e inc k hk g hg v hv t
  cases t
  · exact a inc k hk g hg v hv v hv v hv .act
  · exact a inc k hk g hg v hv v hv v hv .dual

theorem MatrixActions.pull (a : MatrixActions Γ x) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : MatrixActions Δ (x ∘ e) := by
  intro γ Ξ f j
  exact a (e := e ∘ f) ⟨j.port ∘ inc.port,fun k i =>
    (j.value (inc.port k) i).trans (inc.value k (f i))⟩

end PointBoard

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
theorem localActions : PointBoard.MatrixActions Γ (fun i => (branch (y i) (r i)).board) := by
  intro β Δ e inc k hk g hg v hv w hw x hx t
  have s := selected (h.pull e inc) (fun i => r (e i)) (hr.weaken inc)
  have a := Branch.indexedOps s (matrixActions (h.pull e inc) (fun i => r (e i)))
    k hk hg hv hw hx t
  exact a.congr fun i => congrArg bit (propext
    (RowPoints.chart_op_ranked ((branch (y (e i)) (r (e i))).board.localChart (k i))
      (g i) (v i) (w i) (x i) t))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
