module

public import Isomorphism.LogSquared.FrameRAM.CascadeBatch
public import Isomorphism.LogSquared.FrameRAM.SweepChoices

@[expose] public section

/-! # Selecting batch computations uniformly in the row and incoming coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}
section
variable (v : Node) (s : List v.v.P.I) (k : ℕ)
abbrev Cursor := At v s k × GeneratorCoset v.H
abbrev RowId (z : Cursor v s k) := ones z.1.val
abbrev Source (z : Cursor v s k) := v.output (some z.2)
abbrev TestRun (z : Cursor v s k) := (v.current z.2).FilterRun (v.batch s k z.1)
abbrev answerAt (z : Cursor v s k) (u : TestRun v s k z) := (v.current z.2).output u.result.answer
abbrev priceAt (z : Cursor v s k) (u : TestRun v s k z) := charge v (v.batch s k z.1) u.children
end

def Scheduled (Γ : Formula.Context α) (f : α → Policy)
    (s : ∀ i, Cursor (a i) (l i) (k i) → List Ticket) (g : ∀ i, (a i).Filters (l i) (k i)) :=
  OnStates Γ f (fun i => RowId (a i) (l i) (k i)) (fun i => Source (a i) (l i) (k i))
    (fun i => answerAt (a i) (l i) (k i)) s (fun i z => g i z.1 z.2)

set_option maxHeartbeats 520000 in
theorem schedule (main : CFSG) (f : α → Policy) (u : Prepared Γ r a j p)
    (large : ∀ i, (a i).z.M < (a i).v.active) (span : SpanRead Γ a (orders j) k) :
    ∃ (s : ∀ i, Cursor (a i) (orders j i) (k i) → List Ticket)
      (g : ∀ i, (a i).Filters (orders j i) (k i)),
      Scheduled (a := a) (l := orders j) (k := k) Γ f s g ∧
        ∀ i z, Paid (r i) (s i z) (priceAt (a i) (orders j i) (k i) z (g i z.1 z.2)) := by
  let l := orders j
  have h := select (Γ := Γ) (f := f) (J := fun i => Cursor (a i) (l i) (k i))
    (Y := fun i => TestRun (a i) (l i) (k i))
    (fun i => RowId (a i) (l i) (k i)) (fun i => Source (a i) (l i) (k i))
    (fun i => answerAt (a i) (l i) (k i))
    (fun i z y t => Paid (r i) t (priceAt (a i) (l i) (k i) z y))
  have w := h (by
    intro β Δ e inc z hj hc
    let c := fun i => (z i).2
    have v := (u.pull inc).current c hc
    have b := span.pull inc
    have live : SpanRead Δ (fun i => (a (e i)).current (c i)) (fun i => l (e i)) (k ∘ e) :=
      ⟨b.width,b.rows,b.room⟩
    exact filterOne main (f ∘ e) v (fun i => large (e i)) live (fun i => (z i).1) hj)
  obtain ⟨s,g,hg,b⟩ := w
  exact ⟨s,fun i m c => g i (m,c),hg,b⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
