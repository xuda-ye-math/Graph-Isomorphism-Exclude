module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterFixed

@[expose] public section

/-! # Supply the span generator input at each actual delivery -/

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
open PointBoard GI.LogSquared.Positions.Mixed.Chart

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (g : PermList Γ (fun i => cutRows (y i) (r i)))

include h hr g in
theorem deliveryFixed (q : ∀ i, LinePair (y i) (r i))
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board))
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    {w : β → ℕ} [∀ i, Fintype (delivery (y (e i)) (r (e i)) (q (e i))).board.I]
    {d : ∀ i, (delivery (y (e i)) (r (e i)) (q (e i))).board.BranchPlan (w i)}
    {l : ∀ i, BranchPlan.Reached (d i)} (v : BranchPlan.Visible l Δ) :
    PermList Δ (fun i => (batchList (delivery (y (e i)) (r (e i)) (q (e i))).board.D
      (d i).layout (delivery (y (e i)) (r (e i)) (q (e i))).board.s (l i).k).map
      (l i).batchAct) := by
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  have p := prepare h r hr (fun i => (a i).same) t.toLengths
  obtain ⟨m,hm,b⟩ := p.cap
  exact (deliveryGenerators h r hr g q t inc v).fixed (p.tests.pull inc) (hm.weaken inc)
    (fun i => b (e i))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
