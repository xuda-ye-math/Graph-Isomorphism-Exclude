module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Align

@[expose] public section

/-!
# Reading the two pieces of a projected permutation

The projection preserves the old top as an initial segment. On the
other segment the inverse permutation is the right action on labels.
This is used both to choose a cell and to place a transported row.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

namespace Query

variable (q : Query)

abbrev Top := q.joint.range
abbrev old := q.child.problem.oldPart q.a.system
abbrev topBlocks := q.child.problem.newBlocks q.a.system

theorem old_index (z : q.Top) (i : Fin q.child.top) :
    z.val (Fin.castAdd q.count i) = Fin.castAdd q.count (q.old z i) := by
  obtain ⟨g,rfl⟩ := q.joint.rangeRestrict_surjective z
  have he : q.old (q.joint.rangeRestrict g) = q.child.problem.output g :=
    q.child.problem.oldPart_apply q.a.system g
  rw [he]
  change q.joint g _ = _
  rw [← q.joint_eq,Lift.left]

theorem block_index (z : q.Top) (i : q.a.labels) :
    ((z.val)⁻¹ (Fin.natAdd q.child.top (q.orderIndex i))).val =
      q.child.top + label q.a (q.topBlocks.act i z) := by
  obtain ⟨g,rfl⟩ := q.joint.rangeRestrict_surjective z
  have he : q.topBlocks.act i (q.joint.rangeRestrict g) = q.orbit.act i g :=
    q.child.problem.newBlocks_apply q.a.system i g
  rw [he]
  change ((q.joint g)⁻¹ _).val = _
  rw [← map_inv]
  have h := visible_label q.a g⁻¹ i
  change q.joint g⁻¹ (Fin.natAdd q.child.top (q.orderIndex i)) =
    Fin.natAdd q.child.top (q.orderIndex (q.orbit.toPerm g⁻¹ i)) at h
  rw [h,Fin.val_natAdd,map_inv,RightAction.inv_toPerm_apply]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem localAt (g : ∀ a, (x a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (x a).carrier (g a))) :
    Scan.Table Γ (fun a => (x a).localView (g a)) := by
  have hs := h.locals (fun a => [g a]) ((PermList.empty _).cons hg)
  exact hs.get h.parent.support (i := fun _ => ⟨0,by simp⟩) (Num.const _ 0)

theorem topAt (g : ∀ a, (x a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (x a).carrier (g a))) :
    Scan.Table Γ (fun a => (x a).topView (g a)) := by
  have hs := h.tops (fun a => [g a]) ((PermList.empty _).cons hg)
  exact hs.get h.parent.topDegree (i := fun _ => ⟨0,by simp⟩) (Num.const _ 0)

variable (z : ∀ a, (x a).Top) (hz : Scan.Table Γ (fun a => (z a).val))

include hz

theorem old : Scan.Table Γ (fun a => (x a).old (z a)) := by
  let m := fun a => (x a).child.top
  apply Scan.table h.parent.topDegree
  apply ((hz.liftFin m).apply (j := fun t => Fin.castAdd (x t.1).count t.2)
    (Num.finIndex Γ m)).congr
  rintro ⟨a,i⟩
  exact congrArg Fin.val ((x a).old_index (z a) i)

theorem next (i : ∀ a, (x a).a.labels)
    (hi : Num Γ (fun a => label (x a).a (i a))) :
    Num Γ (fun a => label (x a).a ((x a).topBlocks.act (i a) (z a))) := by
  have hm := h.parent.topDegree
  apply (((hz.inv h.jointDegree).apply
    (j := fun a => Fin.natAdd (x a).child.top ((x a).orderIndex (i a))) (hm.add hi)).sub hm).congr
  intro a
  exact (congrArg (· - (x a).child.top) ((x a).block_index (z a) (i a))).trans
    (Nat.add_sub_cancel_left _ _)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
