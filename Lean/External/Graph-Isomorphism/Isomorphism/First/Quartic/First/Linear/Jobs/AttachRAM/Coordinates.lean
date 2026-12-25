module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Tabulate

@[expose] public section

/-!
# Coordinates of the synchronized group

A point in the first segment is moved by the joint top. In the
inverse chart action, a local point in row i goes to the right-action
image of i and is moved there by the inverse local representative
associated to the original row.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Abelian.Types.Projection.Rows AttachRAM.Segments

namespace Query

variable (q : Query)

abbrev width := q.child.width
abbrev chartDegree := q.dimension + q.count * q.width
abbrev lines := q.child.problem.baseRows q.a.system q.a.base q.child.pair
abbrev Sync := q.lines.group
abbrev outer := q.lines.outer
abbrev rowView := q.child.problem.baseView q.a.system q.a.base
abbrev chart := q.lines.numberRows q.rowView
abbrev diagonal := q.child.problem.diagonal q.a.system q.a.base q.child.pair
abbrev position (i : Fin q.count) := q.orderIndex.symm i
abbrev atLabel (z : q.Sync) (i : q.a.labels) := q.lines.atRow z i
abbrev point (i : q.a.labels) (j : Fin q.width) :=
  rowNumbering q.a.labels q.dimension q.width (.inr ⟨i,j⟩)

theorem label_position (i : Fin q.count) :
    label q.a (q.position i) = i.val :=
  congrArg Fin.val (q.orderIndex.apply_symm_apply i)

theorem cell_eq (i : Fin q.count) (j : Fin q.width) :
    cell q.dimension i j = q.point (q.position i) j := by
  apply Fin.ext
  change q.dimension + (j.val + q.width * i.val) =
    q.dimension + (j.val + q.width * label q.a (q.position i))
  rw [q.label_position]

theorem chart_top (z : q.Sync) (i : Fin q.dimension) :
    ((q.chart z)⁻¹ (Fin.castAdd (q.count*q.width) i)).val = ((q.outer z).val⁻¹ i).val := by
  rw [← map_inv]
  have ht := q.lines.numberRows_top q.rowView z⁻¹ i
  rw [map_inv] at ht
  exact congrArg Fin.val ht

theorem chart_cell (z : q.Sync) (i : Fin q.count) (j : Fin q.width) :
    let k := q.position i
    ((q.chart z)⁻¹ (cell q.dimension i j)).val =
      q.dimension + (((q.rowView (q.atLabel z k))⁻¹ j).val +
        q.width * label q.a (q.topBlocks.act k (q.outer z))) := by
  rw [q.cell_eq,← map_inv]
  have he := q.lines.numberRows_apply q.rowView z⁻¹ (.inr ⟨q.position i,j⟩)
  rw [inv_inv,display,RightAction.sum_inr] at he
  exact congrArg Fin.val he

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem chartDegree : Num Γ (fun a => (x a).chartDegree) :=
  h.jointDegree.add (h.count.mul h.parent.support)

theorem chart (z : ∀ a, (x a).Sync)
    (top : Scan.Table Γ (fun a => ((x a).outer (z a)).val))
    (rows : Scan.Table (Γ.bindFin (fun a => (x a).count))
      (fun t => (x t.1).rowView ((x t.1).atLabel (z t.1) ((x t.1).position t.2)))) :
    Scan.Table Γ (fun a => (x a).chart (z a)) := by
  let m := fun a => (x a).dimension
  let n := fun a => (x a).count
  let w := fun t : Σ a, Fin (n a) => (x t.1).width
  have target := (h.liftFin n).next (fun t => (x t.1).outer (z t.1)) (top.liftFin n)
    (fun t => (x t.1).position t.2)
    ((Num.finIndex Γ n).congr (fun t => ((x t.1).label_position t.2).symm))
  have inv : Scan.Table Γ (fun a => ((x a).chart (z a))⁻¹) := by
    apply AttachRAM.Segments.table _ h.jointDegree h.count h.parent.support
    · apply (((top.inv h.jointDegree).liftFin m).apply (j := Sigma.snd) (Num.finIndex Γ m)).congr
      exact fun t => ((x t.1).chart_top (z t.1) t.2).symm
    have width := h.parent.support.liftFin n
    have u := ((rows.inv width).liftFin w).apply (j := Sigma.snd)
      (Num.finIndex (Γ.bindFin n) w)
    apply (((h.jointDegree.liftFin n).liftFin w).add
      (u.add ((width.mul target).liftFin w))).congr
    exact fun t => ((x t.1.1).chart_cell (z t.1.1) t.1.2 t.2).symm
  apply Word.congr (inv.inv h.chartDegree)
  exact fun a => congrArg (Codec.permutation (x a).chartDegree).put (inv_inv _)

end Data

end GI.Quartic.Large.Linear.Jobs.Join
