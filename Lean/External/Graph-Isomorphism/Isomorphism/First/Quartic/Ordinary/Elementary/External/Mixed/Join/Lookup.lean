module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Stages

@[expose] public section

/-!
# Reading a row answer from the ordered child archive

The key is a row and a representative of an eligible left coset.
Selection tests the row first, then the difference of the candidate
and the representative, in the same order as the saved questions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α}

private theorem find {X Y : Type} (l : List X) (p : X → Bool) (f : X → Option Y) :
    ((l.map fun x => (x,f x)).find? (fun z => p z.1)).bind Prod.snd =
      (l.find? p).bind f := by
  rw [List.find?_map]
  change ((l.find? p).map (fun x => (x,f x))).bind Prod.snd = _
  cases l.find? p <;> rfl

private def get {X : Type} (l : List X) (p : X → Bool) (reply : X → Bits) :=
  ((l.find? p).map reply).getD [false]

private theorem lookup {X : α → Type} {l : ∀ i, List (X i)}
    {reply : ∀ i, X i → Bits} (p : ∀ i, X i → Bool)
    (n : Num Γ (fun i => (l i).length))
    (bits : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true)))
    (ans : Archive.Visible Γ reply l) :
    Word Γ (fun i => get (l i) (p i) (reply i)) := by
  let P := fun i => (l i).find? (p i) = none
  apply cases_word (P := P) (find_none (l := l) (q := p) n bits)
  · apply (Word.bit _ false).congr
    intro i
    dsimp only [get]
    rw [show (l i.val).find? (p i.val) = none from i.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  choose q ok using fun i : {i // ¬P i} => Option.ne_none_iff_exists'.mp i.property
  let m := fun i => (l i).length
  let h := fun z : Σ i, Fin (m (e i)) => (⟨e z.1,z.2⟩ : Σ i, Fin (m i))
  have w := Num.pull (Δ := (Γ.reindex e).bindFin fun i => m (e i)) bits h id (by rintro (_ | _) z <;> rfl)
  obtain ⟨j,hj,eq⟩ := find_some (l := fun i => l (e i)) (q := fun i => p (e i))
    (n.reindex e) w ok
  apply ((ans.reindex e).get j hj).congr
  intro i
  dsimp only [get]
  rw [show (l i.val).find? (p i.val) = some (q i) from ok i]
  exact congrArg (reply (e i)) (eq i)

variable {b : α → Batch}

abbrev test (c : Batch) (g : c.eligible) (r : c.rowType) (q : c.taskType) :=
  decide (q.1 = r) && BudgetTest.accepts c.testMap r (q.2⁻¹ * g)

private theorem testWord (budget : Budget) (h : Surface Γ b)
    (g : ∀ i, (b i).eligible) (r : ∀ i, (b i).rowType) (q : ∀ i, (b i).taskType)
    (hg : Scan.Table Γ (fun i => (b i).perm (g i)))
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
    (hq : Word Γ (fun i => (b i).taskWord (q i))) :
    Num Γ (fun i => bit (test (b i) (g i) (r i) (q i) = true)) := by
  obtain ⟨p,w⟩ := Budget.read (b := b) (q := q) hq
  have same := Budget.equal (b := b) (r := fun i => (q i).1) (s := r) p hr
  have k : Scan.Table Γ (fun i => (b i).perm ((q i).2⁻¹ * g i)) := by
    have n := h.visible.total
    apply Word.congr ((w.inv n).mul hg n)
    intro i
    dsimp only
    erw [map_mul,map_inv]
  have yes := budget.accepts h r (fun i => (q i).2⁻¹ * g i) hr k
  apply (bit_and same yes).congr
  intro i
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]

theorem select_eq (z : Hit) (g : z.b.eligible) (r : z.b.rowType) :
    select z g r = (z.b.taskList.find? (test z.b g r)).bind z.answer := by
  unfold select GI.Position.Batches.Context.Corrections.selectRow
  erw [archive z]
  exact find z.b.taskList (test z.b g r) z.answer

theorem selected {u : α → Hit} (budget : Budget) (h : Surface Γ (fun i => (u i).b))
    (tasks : Archive.Visible Γ (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList))
    (ans : Archive.Records Γ id (fun i => (u i).responses))
    (g : ∀ i, (u i).b.eligible) (r : ∀ i, (u i).b.rowType)
    (hg : Scan.Table Γ (fun i => (u i).b.perm (g i)))
    (hr : Word Γ (fun i => (u i).b.rowWord (r i))) :
    Word Γ (fun i => Pullback.reply (reader (u i).b) (select (u i) (g i) (r i))) := by
  let l := fun i => (u i).b.taskList
  let p := fun i => test (u i).b (g i) (r i)
  let m := fun i => (l i).length
  have flags := testWord (α := Σ i, Fin (m i)) (Γ := Γ.bindFin m) budget (h.liftFin m)
    (fun z => g z.1) (fun z => r z.1) (fun z => (l z.1).get z.2)
    (hg.liftFin m) (hr.liftFin m) (@Archive.Visible.entries α Γ (fun i => (u i).b.taskType) (fun i => (u i).b.taskWord) l tasks)
  apply (lookup (l := l) (reply := fun i => (u i).response) p
    (@Archive.Visible.count α Γ (fun i => (u i).b.taskType) (fun i => (u i).b.taskWord) l tasks) flags ans).congr
  intro i
  dsimp only [get,p,l]
  rw [select_eq]
  cases (u i).b.taskList.find? (test (u i).b (g i) (r i)) <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
