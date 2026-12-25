module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Jobs

@[expose] public section

/-!
# Two sweeps for a frame with nonadaptive recursive questions
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α : Type} {Γ : Context α} (M : Machine X) (r : α → X)

/-- In a frame with independent child questions, compute all outgoing
words before consuming any answer. The second sweep can then use a
complete ordered list of answers. -/
def Static (Γ : Context α) (r : α → X) :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
  (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
  ∀ (x : β → X), (∀ i, M.Visit (r (e i)) (x i)) →
  Word Δ (fun i => M.input (x i)) →
    Records Δ M.input (fun i => M.children (x i)) ∧
    (Records Δ M.answer (fun i => M.children (x i)) → Word Δ (fun i => M.answer (x i)))

variable {M r}

private theorem pending {x : α → X} {seen todo : α → List X}
    (cut : ∀ i, M.children (x i) = seen i ++ todo i)
    (calls : Records Γ M.input (fun i => M.children (x i)))
    (answers : Records Γ M.answer seen) :
    Num Γ (fun i => bit (todo i = [])) := by
  apply (bit_isZero (calls.count.sub answers.count)).congr
  intro i
  simp only [cut,List.length_append,Nat.add_sub_cancel_left,List.length_eq_zero_iff]

private theorem send {x : α → X} {seen todo : α → List X}
    (cut : ∀ i, M.children (x i) = seen i ++ todo i)
    (calls : Records Γ M.input (fun i => M.children (x i)))
    (answers : Records Γ M.answer seen) (h : ∀ i, todo i ≠ []) :
    Word Γ (fun i => M.command (x i) (todo i)) := by
  let y := fun i => (todo i).head (h i)
  have eq (i : α) : (todo i) = y i :: (todo i).tail :=
    (List.cons_head_tail (h i)).symm
  have out := calls.read answers.count y (fun i => (todo i).tail)
    (fun i => by rw [cut,List.drop_left]; exact eq i)
  apply (tag 1 out).congr
  intro i
  rw [eq,Machine.command]

theorem Static.handles (h : Static M Γ r) : M.Handles Γ r := by
  intro β Δ e k he x hv seen todo cut hi hl
  have done : Records Δ M.answer seen := hl
  have calls := (h e k he x hv hi).1
  refine cases_word (pending cut calls done) ?_ ?_
  · let j := @Subtype.val β (fun i => todo i = [])
    have ret := (h (Δ := Δ.reindex j) (e ∘ j) k (fun a i => he a (j i))
      (x ∘ j) (fun i => hv (j i)) (hi.reindex j)).2
    have out := ret ((done.reindex j).congr fun i => by
      rw [Function.comp_apply,cut,show todo (j i) = [] from i.property,List.append_nil])
    apply (tag 0 out).congr
    intro i
    rw [i.property,Machine.command]
    rfl
  let j := @Subtype.val β (fun i => ¬todo i = [])
  exact send (x := x ∘ j) (todo := todo ∘ j) (fun i => cut (j i))
    (calls.reindex j) (done.reindex j) (fun i => i.property)
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

