module

public import Isomorphism.LogSquared.LightRAM.Rows

@[expose] public section

/-! # Enumerate the remaining row tasks by their charged transversal -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Position.BudgetTest
open Mixed.Cover
open _root_.GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Budget (cutoff index)

abbrev Win.taskList (w : Win) := BudgetTest.jobs w.b.testMap w.b.listed w.b.x.B.t w.gs

abbrev Win.residual (w : Win) (r : w.b.rowType) :=
  BudgetTest.generators w.b.testMap r w.gs w.b.listed.length w.b.x.B.t

theorem Win.row_mem (w : Win) (q : w.b.taskType) (hq : q ∈ w.taskList) :
    q.1 ∈ w.b.rowList :=
  ((BudgetTest.mem_jobs w.b.testMap w.b.listed w.b.x.B.t w.gs q.1 q.2).mp hq).1

theorem Win.presented (w : Win) (r : w.b.rowType) :
    listGroup (w.residual r) = effective w.b.testMap r := by
  let : Finite w.b.eligible := GI.Position.Batches.Context.Corrections.batch_finite
  rw [effective_eq]
  exact BudgetTest.generated _ _ _ _ _ w.top (w.b.x.N.R.listed_length _)
    (fun i => (GI.Position.Batches.Context.Corrections.restricted_image
      (D := w.b.x.N.D) (U := w.b.U) w.b.trimMap i).trans
        ((w.b.x.N.A.trimmed_local w.b.I i).trans (w.b.x.N.R.sizes i.val)))

namespace Rows

open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {b : α → Win}

abbrev tailsAt (c : Win) (r : c.b.rowType) :=
  tails (effective c.b.testMap r) (BudgetTest.accepts c.b.testMap r) (fun _ => Iff.rfl)
    c.gs (cutoff c.b r)

theorem tailsWord (h : Ready aux Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).b.perm)) (r : ∀ i, (b i).b.rowType)
    (hr : Word Γ (fun i => (b i).b.rowWord (r i))) (ok : ∀ i, r i ∈ (b i).b.rowList) :
    PermList Γ (fun i => (tailsAt (b i) (r i)).map (b i).b.perm) :=
  Solvable.Selection.tails_word (fun i => effective (b i).b.testMap (r i))
    (fun i => (b i).b.perm) (fun i => (b i).gs) (fun i => BudgetTest.accepts (b i).b.testMap (r i))
    (fun _ _ => Iff.rfl) h.surface.visible.total (cutoffNum h.surface r hr ok) gens
    (fun i => index (b i).b (r i)) (matching h.surface r hr)

abbrev jobsAt (c : Win) (r : c.b.rowType) :=
  (representatives c.b.testMap r c.gs c.b.listed.length c.b.x.B.t).map (Prod.mk r)

theorem cell (h : Ready aux Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).b.perm)) (r : ∀ i, (b i).b.rowType)
    (hr : Word Γ (fun i => (b i).b.rowWord (r i))) (ok : ∀ i, r i ∈ (b i).b.rowList) :
    Archive.Visible Γ (fun i => (b i).b.taskWord) (fun i => jobsAt (b i) (r i)) := by
  let l := fun i => tailsAt (b i) (r i)
  let p := fun i (g : (b i).b.eligible) => (r i,g⁻¹)
  let m := fun i => (l i).length
  have hs := tailsWord h gens r hr ok
  have n := Atom.Probe.count (l := l) (f := fun i => (b i).b.perm) hs
  have e := Atom.Probe.entries (l := l) (f := fun i => (b i).b.perm) hs h.surface.visible.total
  have inv : Scan.Table (Γ.bindFin m) (fun z => (b z.1).b.perm ((l z.1).get z.2)⁻¹) := by
    apply Word.congr (e.inv (h.surface.visible.total.liftFin m))
    intro z
    exact congrArg (Codec.permutation _).put (map_inv (b z.1).b.perm ((l z.1).get z.2)).symm
  refine Archive.Visible.congr (Archive.map (f := fun i => (b i).b.taskWord) l p n ?_) ?_
  · exact (Replay.wrapping (hr.liftFin m)).append inv
  intro i
  unfold jobsAt representatives
  rw [List.map_map]
  rfl

private theorem concat (c : Win) : c.b.rowList.flatMap (jobsAt c) = c.taskList := rfl

private theorem pieces (h : Ready aux Γ b)
    (l : ∀ i, List (b i).b.rowType)
    (hl : Archive.Visible Γ (fun i => (b i).b.rowWord) l)
    (valid : ∀ i, ∀ r ∈ l i, r ∈ (b i).b.rowList)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).b.perm)) :
    Archive.Visible (Γ.bindFin fun i => (l i).length)
      (fun z => (b z.1).b.taskWord)
      (fun z => jobsAt (b z.1) ((l z.1).get z.2)) := by
  exact @cell aux (Σ i, Fin (l i).length) (Γ.bindFin fun i => (l i).length)
    (b ∘ Sigma.fst) (h.liftFin fun i => (l i).length)
    (Word.liftFin gens fun i => (l i).length)
    (fun z => (l z.1).get z.2)
    (@Archive.Visible.entries α Γ (fun i => (b i).b.rowType) (fun i => (b i).b.rowWord) l hl)
    (fun z => valid z.1 _ (List.get_mem (l z.1) z.2))

theorem taskList (h : Ready aux Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).b.perm)) :
    Archive.Visible Γ (fun i => (b i).b.taskWord) (fun i => (b i).taskList) := by
  let l := fun i => (b i).b.rowList
  have rows := rowList h.surface
  have list := Archive.flatMap (Γ := Γ) (X := fun i => (b i).b.rowType) (Y := fun i => (b i).b.taskType)
    (f := fun i => (b i).b.taskWord) l (fun i => jobsAt (b i))
    (Archive.Visible.count rows) (pieces h l rows (fun _ _ e => e) gens)
  exact Archive.Visible.congr list (fun i => concat (b i))

theorem residual (h : Ready aux Γ b) (r : ∀ i, (b i).b.rowType)
    (hr : Word Γ (fun i => (b i).b.rowWord (r i))) (ok : ∀ i, r i ∈ (b i).b.rowList) :
    PermList Γ (fun i => ((b i).residual (r i)).map (b i).b.perm) :=
  Solvable.Selection.small_word (fun i => effective (b i).b.testMap (r i))
    (fun i => (b i).b.perm) (fun i => (b i).gs) (fun i => BudgetTest.accepts (b i).b.testMap (r i))
    (fun _ _ => Iff.rfl) h.surface.visible.total (cutoffNum h.surface r hr ok)
    (Ready.eligible h) (fun i => index (b i).b (r i)) (matching h.surface r hr)

end Rows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
