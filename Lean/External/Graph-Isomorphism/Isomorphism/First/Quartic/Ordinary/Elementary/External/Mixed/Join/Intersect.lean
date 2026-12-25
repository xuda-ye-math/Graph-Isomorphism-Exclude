module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Iterate
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Bound
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Lookup

@[expose] public section

/-!
# Compiling the intersection of all rows for one eligible element
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {u : α → Hit}

abbrev partialReply (z : Hit) (g : z.b.eligible) :=
  state (projected z.b) z.b.rowList (select z g)

abbrev tape (z : Hit) (g : z.b.eligible) (k : ℕ) :=
  Pullback.reply (reader z.b) (partialReply z g k)

private theorem step (budget : Budget) (h : Surface Γ (fun i => (u i).b))
    (tasks : Archive.Visible Γ (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList))
    (ans : Archive.Records Γ id (fun i => (u i).responses))
    (g : ∀ i, (u i).b.eligible)
    (hg : Scan.Table Γ (fun i => (u i).b.perm (g i)))
    (j : ∀ i, Fin (u i).b.rowList.length)
    (hj : Num Γ (fun i => (j i).val))
    (old : Word Γ (fun i => tape (u i) (g i) (j i).val)) :
    Word Γ (fun i => tape (u i) (g i) ((j i).val+1)) := by
  let r := fun i => (u i).b.rowList.get (j i)
  have hr := @Archive.Visible.get α Γ (fun i => (u i).b.rowType) (fun i => (u i).b.rowWord)
    (fun i => (u i).b.rowList) (budget.rows h) j hj
  have now := selected (u := u) budget h tasks ans g r hg hr
  have both := intersect h (fun i => partialReply (u i) (g i) (j i).val)
    (fun i => select (u i) (g i) (r i)) old now
  apply (Word.iteLe hj (Num.const _ 0) now both).congr
  intro i
  dsimp only [tape,partialReply,r]
  rw [update]
  split <;> rfl

theorem common (budget : Budget) (h : Surface Γ (fun i => (u i).b))
    (tasks : Archive.Visible Γ (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList))
    (ans : Archive.Records Γ id (fun i => (u i).responses))
    (g : ∀ i, (u i).b.eligible)
    (hg : Scan.Table Γ (fun i => (u i).b.perm (g i))) :
    Word Γ (fun i => Pullback.reply (reader (u i).b) (found (u i) (g i))) := by
  have n := @Archive.Visible.count α Γ (fun i => (u i).b.rowType) (fun i => (u i).b.rowWord)
    (fun i => (u i).b.rowList) (budget.rows h)
  have cap := limit_num (h.visible.child (fun i => (u i).b.i) h.shown).degree
  have init : Word Γ (fun i => tape (u i) (g i) 0) := by
    apply (Word.bit _ false).congr
    intro i
    dsimp only [tape,partialReply]
    rw [initial]
    rfl
  have folded := iterate (fun i => tape (u i) (g i)) n cap init
    (fun i k => length (reader (u i).b) (EqualizerRAM.actual_faithful _ _) _
      (bounded (projected (u i).b) _ _ (short (u i) (g i)) k))
    (fun i k hk => congrArg (Pullback.reply (reader (u i).b)) (hold _ _ _ _ hk))
    (fun {β} {Δ} e a he j hj old =>
      step (u := u ∘ e) budget (h.pull e a he)
        (@Archive.Visible.pull α β Γ Δ (fun i => (u i).b.taskType)
          (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList) tasks e a he)
        (ans.pull e a he) (fun i => g (e i)) (hg.pull e a he) j hj old)
  exact folded.congr fun i => congrArg (Pullback.reply (reader (u i).b))
    (finish (projected (u i).b) (u i).b.rowList (select (u i) (g i)))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
