module

public import Isomorphism.LogSquared.FrameRAM.RadicalSingle
public import Isomorphism.LogSquared.FrameRAM.GradePass
public import Isomorphism.LogSquared.FrameRAM.GradeSize
public import Isomorphism.LogSquared.FrameRAM.ImageLift

@[expose] public section

/-! # Retain the route that produced each restored stabilizer answer -/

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

variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group}

attribute [local instance] subModule subTower residue_normal
open RadicalPass

structure PairRun (D : b.node.Book l) (w : b.Hit) (x : b.Mark) (t : b.group) where
  u : Numbering x
  visits : Route (u.pass D w t) b.period

namespace PairRun
variable (z : PairRun D w x t)

abbrev follow : ∀ _ : Unit, Route (z.u.pass D w t) b.period := Route.one z.visits

abbrev finalReply := Route.last (a := fun _ => z.u.pass D w t)
  (b := fun _ => b.period) z.follow ()

def result : PairReply w x t :=
  z.u.recover D w t z.finalReply.answer (z.finalReply.sound.trans (z.u.pass_labels D w t))

def dims := Route.dims (a := fun _ => z.u.pass D w t) (b := fun _ => b.period) z.follow ()

theorem price : FrameTree.Levels.squares z.dims ≤
    5*b.node.v.d^2*2^(∑ j ∈ b.B, 2*b.node.v.P.w j) ∧ ∀ n ∈ z.dims, n ≤ b.node.v.d :=
  Route.limit (a := fun _ => z.u.pass D w t) (b := fun _ => b.period)
    z.follow () b.primeDimension b.price_exp.le

end PairRun

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
