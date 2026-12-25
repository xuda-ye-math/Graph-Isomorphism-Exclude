module

public import Isomorphism.LogSquared.FrameRAM.LocalRestriction
public import Isomorphism.LogSquared.FrameRAM.DescentRank

@[expose] public section

/-! # Inventory access along the entire history of a ticket -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
variable {r W u : ℕ} {v a : Node} {j : Trail v a}

theorem Keeps.child {b : Sheet} {k : Trail v b.node}
    {t : Inventory v.profile r W u} {s : Inventory b.node.profile r W u}
    (h : Keeps k t s) {x : b.Mark} (c : Sheet.Descent x) (p : b.node.Model) :
    ∃ d : Inventory (c.child p).profile r W u, Keeps (k.trans (Trail.edge c p)) t d := by
  have i : (c.child p).passiveImage ≤ b.node.passiveImage := by
    change (perm (c.child p).v.q.incl).toPerm.range ≤ (perm b.node.v.q.incl).toPerm.range
    rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
    rintro _ ⟨g,rfl⟩
    exact c.from_parent g
  refine ⟨s.erase i b.B,fun y => h.front y.val,?_,h.pool,
    fun g e => h.back (b.node.pad b.B g) (i e),h.cost⟩
  intro g y
  refine (h.label (b.node.pad b.B g) y.val).trans ?_
  apply congrArg (Roster.rank (s.labels y.val))
  exact dite_eq_right y.property

theorem inheritInventory (t : Inventory v.profile r W u) (e : Trail.Lineage v j) :
    ∃ s : Inventory a.profile r W u, Keeps j t s := by
  induction e with
  | first => exact ⟨t,fun _ => rfl,fun _ _ => rfl,rfl,fun _ h => ⟨h,rfl⟩,rfl⟩
  | restrict _ c ih => exact ih.choose_spec.narrow c
  | replay _ h ih => exact ih.choose_spec.replay h
  | child _ c p _ ih => exact ih.choose_spec.child c p
  | tail _ c K y ih => exact ih.choose_spec.residual c K y
end Local

end Node

end GI.LogSquared.FrameRAM
end
