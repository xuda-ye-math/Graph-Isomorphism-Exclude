module

public import Isomorphism.LogSquared.FrameRAM.DescentPassive
public import Isomorphism.LogSquared.FrameRAM.GradePull

@[expose] public section

/-! # Read the parent lift and identify the active and passive projections -/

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

namespace Descent
variable (c : Descent x) {p : b.node.Model}

variable {l : List b.node.v.P.I} (D : b.node.Book l) (w : b.Hit) (p : b.node.Model)

abbrev raise (g : c.q.H) :=
  ((numbering p x).lifts D w).pick (c.inside g)

theorem projected (g : c.q.H) :
    b.outside (c.raise D w p g).val.val = c.q.incl g :=
  congrArg Subtype.val ((numbering p x).pick D w (c.inside g))

theorem quiet_iff (g : c.q.H) (j : (c.child p).v.P.I) :
    b.node.quiet (c.raise D w p g).val.val j.val ↔ (c.child p).quiet g j := by
  have e := congrArg (fun z : b.node.RemainingGroup b.B => z.1 (show
    (b.node.v.P.without b.B).I from j)) (c.projected D w p g)
  exact iff_of_eq (congrArg (fun z : b.node.v.P.T j.val => z = 1) e)

theorem fixes_iff (g : c.q.H) (y : b.node.Y) :
    (c.raise D w p g).val.val ∈ (perm b.node.v.q.incl).stabilizer y ↔
    g ∈ (perm (c.child p).v.q.incl).stabilizer y := by
  have he := congrArg Prod.snd (c.projected D w p g)
  change (perm b.node.v.q.incl).toPerm (c.raise D w p g).val.val = (c.q.incl g).2 at he
  rw [perm,RightAction.toPerm_ofPerm] at he
  exact iff_of_eq (congrArg (fun z : Equiv.Perm b.node.Y => z⁻¹ y = y) he)

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
