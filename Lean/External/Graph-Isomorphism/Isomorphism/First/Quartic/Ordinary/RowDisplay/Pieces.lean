module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Selected

@[expose] public section

/-!
# Independent generators in every row of the enlargement

Lift the restricted top kernel without changing its generator order.
For each row and each kernel generator the enlarged table is the
identity on the top domain. On marks it is the kernel action clipped
to exactly that row. Empty rows therefore contribute identity tables.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked

variable (p : Panel)

theorem root_list :
    (p.x.roots.map p.x.P.top.ker.subtype) = (p.x.input.lift p.x.generators).kernel :=
  Service.liftList_map _ _ p.x.input.kernel_eq.le

theorem root_marks : (p.x.roots.map (p.points.comp p.x.P.top.ker.subtype)) =
    ((p.x.input.lift p.x.generators).kernel).map p.points := by
  change p.x.roots.map (p.points ∘ p.x.P.top.ker.subtype) = _
  rw [← List.map_map,p.root_list]

theorem top_fixed (a : Fin p.k) (g : p.x.P.top.ker) :
    p.v (p.x.P.read (p.x.P.embedAt a g)) = 1 := map_one _

theorem mark_image (a : Fin p.k) (g : p.x.P.top.ker) (y : Fin p.n) :
    p.x.P.value (p.x.P.embedAt a g) y =
      if p.x.P.owner y = a then p.points g.val y else y := by
  change p.x.P.value (p.x.P.patch a (p.x.P.prior g)).val y = _
  split
  · exact p.x.P.patch_inside a (p.x.P.prior g) ‹_›
  · exact p.x.P.patch_outside a (p.x.P.prior g) ‹_›

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem root_marks : PermList Γ (fun i =>
    (p i).x.roots.map ((p i).points.comp (p i).x.P.top.ker.subtype)) :=
  Word.congr (h.on_marks _ (h.kernel _ h.cover)) fun i =>
    congrArg (Codec.permutation _).list.put (p i).root_marks.symm

theorem clipped (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, (p i).x.P.top.ker)
    (hg : Scan.Table Γ (fun i => (p i).points (g i).val)) :
    Scan.Table Γ (fun i => (p i).x.P.value ((p i).x.P.embedAt (a i) (g i))) := by
  let n := fun i => (p i).n
  have hi := Num.finIndex Γ n
  have ho := (h.liftFin n).owner Sigma.snd hi
  apply Scan.table h.marks
  apply (ho.iteEq (ha.liftFin n) ((hg.liftFin n).apply (j := Sigma.snd) hi) hi).congr
  intro j
  simp only [mark_image,Fin.val_inj]
  split <;> rfl

theorem embed (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, (p i).x.P.top.ker)
    (hg : Scan.Table Γ (fun i => (p i).points (g i).val)) :
    Scan.Table Γ (fun i => (p i).x.permutation ((p i).x.P.embedAt (a i) (g i))) := by
  let e := fun i => (p i).x.P.embedAt (a i) (g i)
  let t := fun i => (p i).v ((p i).x.P.read (e i))
  let f := fun i => (p i).x.P.value (e i)
  have ht : Scan.Table Γ t :=
    Word.congr (Scan.Table.identity h.topDegree) fun i =>
      congrArg (Codec.permutation _).put ((p i).top_fixed (a i) (g i)).symm
  exact Atom.Pointwise.join_table h.topDegree h.marks ht (h.clipped a ha g hg)
    (fun i => Lift.left (t i,f i)) (fun i => Lift.right (t i,f i))

theorem partList (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((p i).x.partList (a i)).map (p i).x.permutation) := by
  let l := fun i => (p i).x.roots
  let n := fun i => (l i).length
  let f := fun i => ⇑((p i).points.comp (p i).x.P.top.ker.subtype)
  have hn := Atom.Probe.count (l := l) (f := f) h.root_marks
  have hg := Atom.Probe.entries (l := l) (f := f) h.root_marks h.marks
  have he := (h.liftFin n).embed (fun j => a j.1) (ha.liftFin n)
    (fun j => (l j.1).get j.2) hg
  apply Word.congr (Atom.Probe.mapTables (l := l) (n := fun i => (p i).s + (p i).n)
    (fun i g => (p i).x.permutation ((p i).x.P.embedAt (a i) g)) hn he)
  intro i
  simp only [Presented.partList,List.map_map,Function.comp_def,l]

theorem pieces : PermList Γ (fun i => (p i).x.pieces.map (p i).x.permutation) := by
  let n := fun i => (List.finRange (p i).k).length
  have hr := (h.liftFin n).partList (fun j => atIndex j.2) (index_value _)
  apply Word.congr (collect (fun i a => ((p i).x.partList a).map
    (p i).x.permutation) h.rows hr)
  intro i
  simp only [Presented.pieces,List.map_flatMap]

theorem complete : PermList Γ (fun i => (p i).x.complete.map (p i).x.permutation) := by
  apply Word.congr (h.pieces.append h.lifts)
  intro i
  simp only [Presented.complete,List.map_append]

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

