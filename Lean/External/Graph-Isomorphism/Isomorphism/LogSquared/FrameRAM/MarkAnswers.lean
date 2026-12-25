module

public import Isomorphism.LogSquared.FrameRAM.MarkLookup

@[expose] public section

/-! # One complete answer per reachable pair suffices for all the branch lookups -/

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
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) (x : b.Mark) (t : b.group)


abbrev Hit.test (g : b.group) (i : b.Mark) :=
  Batch.rowTest b.lifts (b.node.inside b.B) b.marks
    (Batch.outsideSource b.R b.K b.node.left) w.success.inside g i

abbrev Hit.pair := Batch.ordered b.marks w.test x (b.marks.act x t)

structure Matrix (D : b.node.Book l) (w : b.Hit) where
  answer : ∀ x : b.Mark, w.Column D x → Option (GeneratorCoset b.group)
  correct : ∀ x j, answers (answer x j) = w.pair x ((w.turns D x).get j)

variable {D w} (M : Matrix D w)

def Matrix.entry := M.answer x (w.locate D x t)

theorem Matrix.exact (g : b.group) :
    g ∈ answers (M.entry x t) ↔ b.marks.act x g = b.marks.act x t ∧ w.test g x := by
  rw [Matrix.entry,M.correct,Hit.pair,show b.marks.act x
    ((w.turns D x).get (w.locate D x t)) = b.marks.act x t from w.located D x t]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
