module

public import Isomorphism.LogSquared.FrameRAM.GradePlan

@[expose] public section

/-! # Restore the projected program response as a complete ordered-pair answer -/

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

open GI.LogSquared.Positions GI.Faithful GI.RAM.ShortRead
open scoped _root_.Classical

namespace Sheet
open GI.Service Blocks.Operators Blocks.Sections
attribute [local instance] subModule subTower residue_normal
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite

variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) {x : b.Mark} (t : b.group) (u : Numbering x)

attribute [local instance] finiteSpace
variable {p : b.node.Model} (R : Model.Room p)

attribute [local instance] finiteImage

def Numbering.after {Q : Type*} {A : Q → Type*}
    (z : Query A (Stack.Reply (w.required x t))) (f : ∀ q, A q) : PairReply w x t :=
  u.recover D w t (z.run f).answer (z.run f).sound

def solved (x : b.Mark) (r : (numbering p x).Grades D w t) :=
  (numbering p x).after D w t (program D w t R x r)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
