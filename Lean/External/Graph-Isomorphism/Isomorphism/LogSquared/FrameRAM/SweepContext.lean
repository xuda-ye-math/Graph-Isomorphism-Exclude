module

public import Isomorphism.LogSquared.FrameRAM.SweepRank
public import Isomorphism.LogSquared.FrameRAM.OrderedScreen

@[expose] public section

/-! # Keep the model, the ordered book and its cut operations together under restriction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {D : ∀ i, (a i).Book (l i)} {p : ∀ i, (a i).Model} {R : ∀ i, Model.Room (p i)}


structure ContextData (Γ : Formula.Context α) (a : α → Node)
    (l : ∀ i, List (a i).v.P.I) (p : ∀ i, (a i).Model)
    (R : ∀ i, Model.Room (p i)) (D : ∀ i, (a i).Book (l i)) : Prop where
  cuts : Model.Cuts Γ p l
  ready : Model.Ready Γ R
  book : Book.Read Γ D

namespace Sheet
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I}
    {D : ∀ i, (b i).node.Book (l i)} {p : ∀ i, (b i).node.Model}
    {R : ∀ i, Model.Room (p i)} {ys : ∀ i, List (b i).node.Y}

theorem Board.solve (board : Board Γ b l ys)
    (h : ContextData Γ (fun i => (b i).node) l p R D)
    (cap : Num Γ (fun i => (b i).costCap)) (heavy : ∀ i, (b i).Heavy)
    (earlier : Earlier Γ b) (main : CFSG) (scale : Scale Γ (fun i => (b i).node))
    (n : α → ℕ) (hn : Num Γ n) (hi : ∀ i, (b i).K.index ≤ n i) :
    ∃ r : ∀ i, (b i).node.FilterRun (b i).B,
      Word Γ (fun i => (b i).node.output (r i).result.answer) :=
  (board.toRead.display (l := l) (D := D) h.book board.mask scale).solve
    (p := p) (R := R) board h.cuts h.ready cap heavy earlier main n hn hi

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
