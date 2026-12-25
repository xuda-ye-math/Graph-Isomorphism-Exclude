module

public import Isomorphism.LogSquared.FrameRAM.AnchorReady

@[expose] public section

/-! # Equip the entire indexed family before calling the recursive algorithm -/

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

variable (r : ∀ i, Anchor (x i) (p i))

abbrev count := fun i => (r i).z.requests.length

abbrev children (t : Σ i, Fin (count r i)) :=
  ((r t.1).stack ((r t.1).z.requests.get t.2)).node

abbrev Given (Γ : Formula.Context α) :=
  Bands.Prepared Γ (fun i => (r i).z) (fun i => (r i).host)

theorem batch (h : ContextReady Γ x p) (a : Given r Γ) :
    Equipped (Γ.bindFin (count r)) (children r) := by
  have inc : Inclusion Γ (Γ.bindFin (count r)) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact single (h.pull inc) (fun t => r t.1) (fun t => (r t.1).z.requests.get t.2)
    a.toScanData.atEntries

theorem solve (h : ContextReady Γ x p) (a : Given r Γ)
    (next : Equipped (Γ.bindFin (count r)) (children r) →
      Solved (Γ.bindFin (count r)) (children r)) :
    ∃ y : ∀ i, Stack.Reply (Bands.Record.labels (M := (r i).layer)),
      Word Γ (fun i => Solvable.reply (r i).host.act (y i).answer) := by
  have u := next (batch r h a)
  obtain ⟨l,ys,R,D,w,t,b,v,c,s,d⟩ := h
  exact a.slices (imageService (x := x) (p := p) (R := R) s
    (fun i => (r i).embed) (fun i => (r i).injective)) u

end Anchor

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
