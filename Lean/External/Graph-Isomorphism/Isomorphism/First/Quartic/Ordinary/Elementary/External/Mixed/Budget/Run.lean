module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Accept
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Price

@[expose] public section

/-!
# Computing the complete mixed kernel test

The tail search uses the actual subgroup index bound at the current
row. We reverse each representative once and retain the source row in
the displayed job. Each job then has exactly the answer test used in
the algebra and lookup stages.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Position.BudgetTest

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

abbrev tailsAt (c : Batch) (r : c.rowType) :=
  tails (effective c.testMap r) (BudgetTest.accepts c.testMap r) (fun _ => Iff.rfl)
    c.gs (cutoff c r)

theorem tailsWord (h : Surface Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).perm)) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) (ok : ∀ i, r i ∈ (b i).rowList) :
    PermList Γ (fun i => (tailsAt (b i) (r i)).map (b i).perm) :=
  Solvable.Selection.tails_word (fun i => effective (b i).testMap (r i))
    (fun i => (b i).perm) (fun i => (b i).gs) (fun i => BudgetTest.accepts (b i).testMap (r i))
    (fun _ _ => Iff.rfl) h.visible.total (cutoffNum h r hr ok) gens
    (fun i => index (b i) (r i)) (matching h r hr)

abbrev jobsAt (c : Batch) (r : c.rowType) :=
  (representatives c.testMap r c.gs c.listed.length c.x.B.t).map (Prod.mk r)

theorem cell (h : Surface Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).perm)) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) (ok : ∀ i, r i ∈ (b i).rowList) :
    Archive.Visible Γ (fun i => (b i).taskWord) (fun i => jobsAt (b i) (r i)) := by
  let l := fun i => tailsAt (b i) (r i)
  let p := fun i (g : (b i).eligible) => (r i,g⁻¹)
  let m := fun i => (l i).length
  have hs := tailsWord h gens r hr ok
  have n := Atom.Probe.count (l := l) (f := fun i => (b i).perm) hs
  have e := Atom.Probe.entries (l := l) (f := fun i => (b i).perm) hs h.visible.total
  have inv : Scan.Table (Γ.bindFin m) (fun z => (b z.1).perm ((l z.1).get z.2)⁻¹) := by
    apply Word.congr (e.inv (h.visible.total.liftFin m))
    intro z
    exact congrArg (Codec.permutation _).put (map_inv (b z.1).perm ((l z.1).get z.2)).symm
  refine Archive.Visible.congr (Archive.map (f := fun i => (b i).taskWord) l p n ?_) ?_
  · exact (Replay.wrapping (hr.liftFin m)).append inv
  intro i
  unfold jobsAt representatives
  rw [List.map_map]
  rfl

private theorem concat (c : Batch) : c.rowList.flatMap (jobsAt c) = c.taskList := rfl

private theorem pieces (h : Surface Γ b)
    (l : ∀ i, List (b i).rowType)
    (hl : Archive.Visible Γ (fun i => (b i).rowWord) l)
    (valid : ∀ i, ∀ r ∈ l i, r ∈ (b i).rowList)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).perm)) :
    Archive.Visible (Γ.bindFin fun i => (l i).length)
      (fun z => (b z.1).taskWord)
      (fun z => jobsAt (b z.1) ((l z.1).get z.2)) := by
  exact @cell (Σ i, Fin (l i).length) (Γ.bindFin fun i => (l i).length)
    (b ∘ Sigma.fst) (h.liftFin fun i => (l i).length)
    (Word.liftFin gens fun i => (l i).length)
    (fun z => (l z.1).get z.2)
    (@Archive.Visible.entries α Γ (fun i => (b i).rowType) (fun i => (b i).rowWord) l hl)
    (fun z => valid z.1 _ (List.get_mem (l z.1) z.2))

theorem taskList (h : Surface Γ b)
    (gens : PermList Γ (fun i => (b i).gs.map (b i).perm)) :
    Archive.Visible Γ (fun i => (b i).taskWord) (fun i => (b i).taskList) := by
  let l := fun i => (b i).rowList
  have rows := rowList h
  have list := Archive.flatMap (Γ := Γ) (X := fun i => (b i).rowType) (Y := fun i => (b i).taskType)
    (f := fun i => (b i).taskWord) l (fun i => jobsAt (b i))
    (Archive.Visible.count rows) (pieces h l rows (fun _ _ e => e) gens)
  exact Archive.Visible.congr list (fun i => concat (b i))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

theorem budget : Budget where
  rows := Budget.rowList
  jobs := Budget.taskList
  accepts := Budget.check

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut
