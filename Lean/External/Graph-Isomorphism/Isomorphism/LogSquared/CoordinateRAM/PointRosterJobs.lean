module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterRows

@[expose] public section

/-! # Read all three generator lists at the scheduled job under context extension -/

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
open PointBoard

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (g : PermList Γ (fun i => cutRows (y i) (r i)))

include h hr g

theorem rowColors {x : α → PointBoard} (eq : ∀ i, (branch (y i) (r i)).board = x i) :
    CutRow.Colors Γ x ∧ CutRow.SameColors Γ x := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext eq).symm
  exact ⟨colors h r hr,allColors h r hr g⟩

theorem generatorRows {x : α → PointBoard} (eq : ∀ i, (branch (y i) (r i)).board = x i)
    (t : CoverTests Γ x) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) {w : β → ℕ} [∀ i, Fintype (x (e i)).I]
    {d : ∀ i, (x (e i)).BranchPlan (w i)} {l : ∀ i, BranchPlan.Reached (d i)}
    (v : BranchPlan.Visible l Δ) : RosterRead.Generators Δ l := by
  have p := prepare h r hr eq t.toLengths
  obtain ⟨c,s⟩ := rowColors h r hr g eq
  obtain ⟨m,hm,le⟩ := p.room
  exact RosterRead.generators (x := fun i => x (e i)) (r := w) (d := d) (l := l)
    v (p.tests.pull inc) ⟨_,hm.weaken inc,fun i => le (e i)⟩
    (t.pull inc) (c.pull inc) (s.pull inc)

theorem deliveryGenerators (q : ∀ i, LinePair (y i) (r i))
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board))
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    {w : β → ℕ} [∀ i, Fintype (delivery (y (e i)) (r (e i)) (q (e i))).board.I]
    {d : ∀ i, (delivery (y (e i)) (r (e i)) (q (e i))).board.BranchPlan (w i)}
    {l : ∀ i, BranchPlan.Reached (d i)} (v : BranchPlan.Visible l Δ) :
    RosterRead.Generators Δ l := by
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  exact generatorRows h r hr g (fun i => (a i).same) t inc v

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
