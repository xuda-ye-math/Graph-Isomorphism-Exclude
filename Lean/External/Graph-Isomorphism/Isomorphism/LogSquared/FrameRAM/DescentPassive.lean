module

public import Isomorphism.LogSquared.FrameRAM.Descent

@[expose] public section

/-! # The passive action of every descendant factors through the parent -/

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

theorem from_parent (g : c.q.H) : ∃ y : b.node.H, (b.node.v.q.incl y).2 = (c.q.incl g).2 := by
  obtain ⟨y,hy⟩ := onto x (c.inside g)
  have he := congrArg (fun z : image x => (padded x z).2) hy
  refine ⟨y.val.val,?_⟩
  change (perm b.node.v.q.incl).toPerm y.val.val = (c.q.incl g).2 at he
  rw [perm,RightAction.toPerm_ofPerm] at he
  exact he

private theorem smaller {Y : Type} {H K : Subgroup (Equiv.Perm Y)}
    (h : Group.IsSolvable K) (e : H ≤ K) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective e)

theorem passive (h : Group.IsSolvable (perm b.node.v.q.incl).toPerm.range) (p : b.node.Model) :
    Group.IsSolvable (perm (c.child p).v.q.incl).toPerm.range := by
  have le : (perm (c.child p).v.q.incl).toPerm.range ≤ (perm b.node.v.q.incl).toPerm.range := by
    rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
    rintro z ⟨g,rfl⟩
    exact c.from_parent g
  exact smaller h le

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
