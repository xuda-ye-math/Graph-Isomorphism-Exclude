module

public import Isomorphism.LogSquared.FrameRAM.Anchor

@[expose] public section

/-! # Inherit all cyclic inputs for the actual scheduled stack -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

open Blocks Blocks.Sections
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue

namespace Anchor
variable {p : b.node.Model} (r : Anchor x p)

variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} {r : ∀ i, Anchor (x i) (p i)}
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

def ContextReady (Γ : Formula.Context α) {b : α → Sheet} (x : ∀ i, (b i).Mark)
    (p : ∀ i, (b i).node.Model) : Prop :=
  ∃ (l : ∀ i, List (b i).node.v.P.I) (ys : ∀ i, List (b i).node.Y)
    (R : ∀ i, Model.Room (p i)) (D : ∀ i, (b i).node.Book (l i))
    (w : ∀ i, (b i).Hit) (t : ∀ i, (b i).group),
    Board Γ b l ys ∧ Projected Γ D w x t (fun i => numbering (p i) (x i)) ∧
      Model.Cuts Γ p l ∧ Model.Ready Γ R ∧ Book.Read Γ D

theorem ContextReady.pull (h : ContextReady Γ x p) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    ContextReady Δ (b := b ∘ e) (fun i => x (e i)) (fun i => p (e i)) := by
  obtain ⟨l,ys,R,D,w,t,a,u,c,s,d⟩ := h
  exact ⟨fun i => l (e i),fun i => ys (e i),fun i => R (e i),fun i => D (e i),
    fun i => w (e i),fun i => t (e i),a.pull inc,u.pull inc,
    Model.Cuts.pull (p := p) (l := l) c inc,Model.Ready.pull (p := p) (R := R) s inc,
    d.pull inc⟩

theorem single (h : ContextReady Γ x p) (r : ∀ i, Anchor (x i) (p i)) (j : ∀ i, (r i).z.Key)
    (a : Node.Data Γ (fun i => ((r i).stack (j i)).node)) :
    Equipped Γ (fun i => ((r i).stack (j i)).node) := by
  obtain ⟨l,ys,R,D,w,t,b,v,c,s,d⟩ := h
  exact Descent.equipped (fun i => (r i).descent (j i)) b v c s d a
    (a.algebra (fun i => ((r i).stack (j i)).detects))

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
