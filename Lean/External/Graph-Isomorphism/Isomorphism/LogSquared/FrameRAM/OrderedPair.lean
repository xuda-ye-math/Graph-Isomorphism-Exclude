module

public import Isomorphism.LogSquared.FrameRAM.MarkFilter

@[expose] public section

/-! # Reduce a reachable ordered comparison to a transporter within the row stabilizer -/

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


abbrev arrows := {g : b.stop x | w.test (g.val*t) x}

structure PairReply (w : b.Hit) (x : b.Mark) (t : b.group) where
  answer : Option (GeneratorCoset (b.stop x))
  correct : answers answer = arrows w x t

variable {w x t} (r : PairReply w x t)

def PairReply.restore := Dispatch.Result.shift (b.stop x).subtype t r.answer

theorem PairReply.exact : answers r.restore = w.pair x t := by
  rw [PairReply.restore,Dispatch.Result.shift_exact,r.correct]
  exact Set.ext (Batch.shifted_iff b.marks w.test x t)

abbrev Hit.turn (w : b.Hit) (x : b.Mark) (j : w.Column D x) := (w.turns D x).get j

def Hit.solutions (w : b.Hit)
    (answers : ∀ x (j : w.Column D x), PairReply w x (w.turn D x j)) :
    Matrix D w where
  answer x j := (answers x j).restore
  correct x j := (answers x j).exact

def stabilizerGens (w : b.Hit) (x : b.Mark) :=
  asMembers (b.stop x) (w.stabilizers D x) (w.stabilizes D x)

theorem stabilizerTop (w : b.Hit) (x : b.Mark) :
    listGroup (stabilizerGens D w x) = ⊤ :=
  asMembers_generated _ _ _

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
