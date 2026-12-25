module

public import Isomorphism.LogSquared.FrameRAM.CascadePair
public import Isomorphism.LogSquared.FrameRAM.CascadeArchive

@[expose] public section

/-! # A uniform choice of all ordered comparisons on a live sheet -/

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
open GI.Service Sheet GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Auxiliary.SingleExponential.Double
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y} {r : α → Root} {f : α → Policy}

section
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l) (w : b.Hit)

abbrev Cell := Σ x, w.Column D x
abbrev Row (z : Cell D w) := name D z.1
abbrev Column (z : Cell D w) := ones z.2.val
abbrev DataAt (z : Cell D w) := PairRun D w z.1 (w.turn D z.1 z.2)
abbrev putAt (z : Cell D w) (u : DataAt D w z) := b.code u.result.restore
abbrev values (g : Grid D w) := book (roster (b := b) D) g.matrix.line
end

def CellsReady (Γ : Formula.Context α) {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    {D : ∀ i, (b i).node.Book (l i)} {w : ∀ i, (b i).Hit} (f : α → Policy)
    (s : ∀ i, Cell (D i) (w i) → List Ticket) (g : ∀ i, Grid (D i) (w i)) :=
  OnStates Γ f (fun i => Row (D i) (w i)) (fun i => Column (D i) (w i))
    (fun i => putAt (D i) (w i)) s (fun i z => (g i).run z.1 z.2)

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap)) (h : Bridge Γ r b p)
include board cuts ready cap h

set_option maxHeartbeats 500000 in
theorem populate (d : Display Γ (b := b) D) (w : ∀ i, (b i).Hit) (f : α → Policy) :
    ∃ (s : ∀ i, Cell (D i) (w i) → List Ticket) (g : ∀ i, Grid (D i) (w i)),
      CellsReady Γ f s g ∧
      ∀ i z, Bill (r i) (b i) (s i z) ((g i).run z.1 z.2).dims := by
  have v := select (Γ := Γ) (f := f) (J := fun i => Cell (D i) (w i))
    (Y := fun i => DataAt (D i) (w i))
    (fun i => Row (D i) (w i)) (fun i => Column (D i) (w i))
    (fun i => putAt (D i) (w i)) (fun i _ y l => Bill (r i) (b i) l y.dims)
  have out := v (by
    intro β Δ e inc z m n
    have a := Display.ordered (b := b ∘ e) (l := fun i => l (e i))
      (D := fun i => D (e i)) (w := fun i => w (e i))
      (x := fun i => (z i).1) (d.pull inc) m (fun i => (z i).2) n
    exact ordered (p := fun i => p (e i)) (R := fun i => R (e i)) (board.pull inc)
      (Model.Cuts.pull (p := p) (l := l) cuts inc)
      (Model.Ready.pull (p := p) (R := R) ready inc) (cap.weaken inc) (h.pull inc) (f ∘ e) a)
  obtain ⟨s,u,t,k⟩ := out
  exact ⟨s,fun i => ⟨fun x j => u i ⟨x,j⟩⟩,t,k⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
