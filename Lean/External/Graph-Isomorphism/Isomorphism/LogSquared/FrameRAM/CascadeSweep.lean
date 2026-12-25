module

public import Isomorphism.LogSquared.FrameRAM.CascadeTurn

@[expose] public section

/-! # All running cosets in one bounded register -/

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
variable {s : ∀ i, Cursor (a i) (l i) (k i) → List Ticket}
  {g : ∀ i, (a i).Filters (l i) (k i)}
theorem runSweep (h : Entry Γ a l) (span : SpanRead Γ a l k)
    (op : Scheduled (a := a) (l := l) (k := k) Γ f s g) :
    Stage Γ (fun i => dialogue (f i) (actual (s i) (g i)))
      (fun i => (a i).output (swept (screens (g i)))) := by
  have count := Atom.Probe.count (l := fun i => (a i).seeds) (f := fun i => ⇑(a i).act) h.seeds
  have bound := capacity_num h.degree (count.add (h.degree.mul h.degree))
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  have init : Word Γ (fun i => running (g i) 0) :=
    (Word.bit _ true).append (Word.append h.seeds one)
  intro β Δ e inc
  exact fold (s := fun i => atCalls (s i) (g i)) (w := fun i => running (g i))
    (f := f) init span.rows (sweepTurn h op) bound
    (fun i n _ => fits _ _ _ (sweep_space _ n)) inc
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
