module

public import Isomorphism.LogSquared.FrameRAM.CascadeScreen

@[expose] public section

/-! # A failed alignment has no columns and issues no requests -/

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

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap)) (h : Bridge Γ r b p)
include board cuts ready cap h

theorem boardRun (d : Display Γ (b := b) D) (f : α → Policy) (main : CFSG)
    (hi : ∀ i, (b i).K.index ≤ (b i).costCap) :
    Yield Γ f (Y := fun i => (b i).node.FilterRun (b i).B)
      (fun i z => (b i).node.output z.result.answer)
      (fun i z l => Bill (r i) (b i) l z.children) := by
  apply branch (P := fun i => (b i).reply.answer = none)
    (Solvable.absent (fun i => (b i).node.act) _ d.reply)
  · let T := {i // (b i).reply.answer = none}
    let g := fun (i : T) (w : (b i.val).Hit) =>
      (show Grid (D i.val) w from by have := i.property.symm.trans w.eq; contradiction)
    refine ⟨fun _ => [],fun i => filters (b := b i.val) (D i.val) main
      (R i.val).meets (b i.val).costCap (hi i.val) (g i),?_,fun _ => Bill.empty⟩
    apply done
    apply (Word.bit _ false).congr
    intro i
    exact (congrArg (b i.val).node.output
      (miss main (b i.val) (fun z => ((g i z).matrix).result (R i.val).meets
        (b i.val).costCap (hi i.val)) i.property)).symm
  let e := sourceIndex b
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  choose c hc using fun i : Live b => Option.ne_none_iff_exists'.mp i.property
  exact live (p := fun i => p (e i)) (R := fun i => R (e i))
    (board.pull inc) (Model.Cuts.pull (p := p) (l := l) cuts inc)
    (Model.Ready.pull (p := p) (R := R) ready inc)
    (cap.weaken inc) (h.pull inc) (d.pull inc) (fun i => ⟨c i,hc i⟩)
    (f ∘ e) main (fun i => hi (e i))
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
