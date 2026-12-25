module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Coordinates

@[expose] public section

/-!
# Inserting independently computed generators in the chart

Each row contributes its own ordered list. The image of an element
acts on one row alone. Concatenation uses the transmitted traversal
order, even when the local lists have different lengths.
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

abbrev Fiber := (q.child.problem.baseTop q.a.system q.a.base).ker
abbrev fiberView := q.rowView.comp q.Fiber.subtype

theorem one_letter (i : q.a.labels) (g : q.Fiber) (j : Fin q.count) :
    (if j.val = label q.a i then q.fiberView g else 1) =
      q.rowView (q.atLabel (q.lines.single i g) (q.position j)) := by
  change _ = q.rowView (((Pi.mulSingle i g : q.a.labels → q.Fiber) (q.position j)).val)
  have he : j.val = label q.a i ↔ q.position j = i := by
    rw [← q.label_position j]
    exact (label_injective q.a).eq_iff
  by_cases h : j.val = label q.a i
  · rw [ite_eq_left h,he.mp h,Pi.mulSingle_eq_same]
    rfl
  rw [ite_eq_right h,Pi.mulSingle_eq_of_ne (mt he.mpr h),Subgroup.coe_one,map_one]

theorem label_get (i : Fin (labels q.a).length) :
    label q.a ((labels q.a).get i) = i.val := by
  let j := i.cast (AttachmentOrder.length (I := q.a.labels))
  have hg : (labels q.a).get i = q.position j := by
    have ht := ordinal_get q.a (q.position j)
    change (labels q.a).get ((q.orderIndex (q.orderIndex.symm j)).cast _) = _ at ht
    rw [q.orderIndex.apply_symm_apply] at ht
    exact ht
  rw [hg,q.label_position]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem single (i : ∀ a, (x a).a.labels) (hi : Num Γ (fun a => label (x a).a (i a)))
    (g : ∀ a, (x a).Fiber) (hg : Scan.Table Γ (fun a => (x a).fiberView (g a))) :
    Scan.Table Γ (fun a => (x a).chart ((x a).lines.single (i a) (g a))) := by
  let n := fun a => (x a).count
  apply h.chart (fun a => (x a).lines.single (i a) (g a))
  · exact Scan.Table.identity h.jointDegree
  apply Word.congr (Word.iteEq (Num.finIndex Γ n) (hi.liftFin n)
    (hg.liftFin n) (Scan.Table.identity (h.parent.support.liftFin n)))
  intro k
  have e := (x k.1).one_letter (i k.1) (g k.1) k.2
  dsimp only
  rw [← e]
  split <;> rfl

theorem labelCount : Num Γ (fun a => (labels (x a).a).length) :=
  h.count.congr (fun a => (AttachmentOrder.length (I := (x a).a.labels)).symm)

end Data
end GI.Quartic.Large.Linear.Jobs.Join
