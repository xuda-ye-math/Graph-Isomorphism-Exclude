module

public import Isomorphism.LogSquared.FrameRAM.GradeResult
public import Isomorphism.LogSquared.FrameRAM.DescentRank
public import Isomorphism.LogSquared.FrameRAM.ImageProject

@[expose] public section

/-! # Complete one row comparison with recursive access confined to lower panel rank -/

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


variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {p : ∀ i, (b i).node.Model} {R : ∀ i, Model.Room (p i)}
    {ys : ∀ i, List (b i).node.Y}

variable (board : Board Γ b l ys) (cuts : Model.Cuts Γ p l) (ready : Model.Ready Γ R)
    (cap : Num Γ (fun i => (b i).costCap))
    (heavy : ∀ i, (b i).Heavy) (earlier : Earlier Γ b)
include board cuts ready cap heavy earlier

theorem Ordered.result (h : Ordered Γ D w x t) :
    ∃ r : ∀ i, PairRun (D i) (w i) (x i) (t i),
      Word Γ (fun i => Solvable.reply (atRow (x i)) (r i).result.answer) := by
  have v := h.project cuts board.mask
  have z := h.problem (m := fun i => (R i).meets) board.entry board.points board.mask
    (Model.Ready.meets (a := fun i => (b i).node) (p := p) (R := R) ready)
  have c : Anchor.ContextReady Γ x p :=
    ⟨l,ys,R,D,w,t,board,v,cuts,ready,h.book⟩
  exact z.pairReply v board c (earlier.down heavy x p)
    (board.toRead.residual cuts board.mask x) cap

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
