module

public import Isomorphism.SingleExponential.Chief.Mixed.Accounting
public import Isomorphism.SingleExponential.Chief.Mixed.Finish
public import Isomorphism.SingleExponential.Chief.Mixed.Read

@[expose] public section

/-!
# The exact return path after evaluating the subset table
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open Archive

variable {α : Type} {Γ : Context α} {x : α → Job} {mail : Job → Bits}

def Restore (Γ : Context α) (x : α → Job) :=
  ∀ z : ∀ i, GeneratorCoset (x i).N.L,
    Word Γ (fun i => Pullback.coset (x i).act (z i)) →
      Word Γ (fun i => Pullback.reply (x i).act ((x i).restore (z i)))

def Merge (Γ : Context α) (x : α → Job) :=
  Readable Γ x → Word Γ (fun i => Pullback.reply (x i).act
    (((x i).subset.run (x i).cells).run (x i).N.intersection))

structure Actions (Γ : Context α) (x : α → Job) (mail : Job → Bits) : Prop where
  degree : Num Γ (fun i => (x i).width)
  entries : Entries Γ x mail
  merge : Merge Γ x
  restore : Restore Γ x

namespace Actions

variable (h : Actions Γ x mail)
include h

theorem joined (d : Records Γ Job.answer (fun i => (x i).children)) :
    Word Γ (fun i => Pullback.reply (x i).act (x i).relaxed) :=
  (h.merge (h.entries.read d)).congr fun i =>
    congrArg (Pullback.reply (x i).act) (x i).via_cells.symm

theorem repaired (d : Records Γ Job.answer (fun i => (x i).children)) :
    Word Γ (fun i => Pullback.reply (x i).act (x i).repaired) := by
  have z := h.joined d
  let y := fun i => (x i).relaxed.getD ⟨[],1⟩
  have out := h.restore y
    (Pullback.content (fun i => (x i).act) (fun i => (x i).relaxed) h.degree z)
  apply (z.iteTop out (Word.bit Γ false)).congr
  intro i
  unfold y Job.repaired
  cases (x i).relaxed <;> rfl

theorem replay (d : Records Γ Job.answer (fun i => (x i).children)) :
    Word Γ (fun i => (x i).answer) :=
  Job.shortened h.degree (h.repaired d)

end Actions

theorem handles {r : α → Job}
    (h : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
      (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
      ∀ y : β → Job, (∀ i, (machine mail).Visit (r (e i)) (y i)) →
      Word Δ (fun i => mail (y i)) → Actions Δ y mail) :
    (machine mail).Handles Γ r := by
  apply Static.handles
  intro β Δ e k he y hy hi
  simp only [machine] at hi ⊢
  have done := h e k he y hy hi
  exact ⟨done.entries.outgoing,done.replay⟩
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential


