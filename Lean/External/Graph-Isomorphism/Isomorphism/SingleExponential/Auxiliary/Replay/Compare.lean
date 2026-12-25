module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Split

@[expose] public section

/-!
# The exact comparison frame

The finite normalization program decides whether to enumerate a split
or start a restriction. The rest of the comparison frame is uniform in
that program and in all the answers it will receive.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α} {x : α → Node B read}

def Inspector (E : Encoding D) : Prop :=
  ∀ {α : Type} {Γ : Context α} {x : α → Node B read}, Visible E Γ x →
    Word Γ (fun i => E.inspection (x i) (D.inspect (x i)))

private theorem right_case {A B : Type*} (s : A ⊕ B) (h : s.isRight = true) :
    ∃ b, s = .inr b := by cases s <;> simp_all

private theorem left_case {A B : Type*} (s : A ⊕ B) (h : ¬s.isRight = true) :
    ∃ a, s = .inl a := by cases s <;> simp_all

theorem compare (v : Visible E Γ x)
    (w : Word Γ (fun i => E.inspection (x i) (D.inspect (x i))))
    (seen todo : α → List D.Job)
    (cut : ∀ i, D.comparisons (x i) (D.inspect (x i)) = seen i ++ todo i)
    (log : Archive.Records Γ (output D) seen) :
    Word Γ (fun i => E.machine.command (.compare (x i)) (todo i)) := by
  let P := fun i => (D.inspect (x i)).isRight = true
  have test : Num Γ (fun i => bit (P i)) := by
    apply w.headField.congr
    intro i
    unfold P
    cases D.inspect (x i) <;> simp [Encoding.inspection,bit]
  refine cases_word test ?_ ?_
  · let e := @Subtype.val α P
    choose h he using fun i : {i // P i} => right_case (D.inspect (x (e i))) i.property
    have hw : Word (Γ.reindex e) (fun i => E.normal (x (e i)) (h i)) := by
      apply (Replay.payload (w.reindex e)).congr
      intro i
      simp only [Function.comp_apply,he,Encoding.inspection,Replay.body_tag]
    have hc := normal (v.reindex e) h hw (seen ∘ e) (todo ∘ e)
      (fun i => by simpa only [Function.comp_apply,he] using cut (e i)) (log.reindex e)
    apply hc.congr
    intro i
    change _ = E.machine.command (.compare (x (e i))) (todo (e i))
    rw [E.compare_command,he]
    rfl
  · let e := @Subtype.val α (fun i => ¬ P i)
    choose b he using fun i : {i // ¬ P i} => left_case (D.inspect (x (e i))) i.property
    have hw : Archive.Records (Γ.reindex e) E.input
        (fun i => D.comparisons (x (e i)) (.inl (b i))) := by
      apply (Replay.payload (w.reindex e)).congr
      intro i
      simp only [Function.comp_apply,he,Encoding.inspection,Replay.body_tag]
    have hc := split (v.reindex e) b hw (seen ∘ e) (todo ∘ e)
      (fun i => by simpa only [Function.comp_apply,he] using cut (e i)) (log.reindex e)
    apply hc.congr
    intro i
    change _ = E.machine.command (.compare (x (e i))) (todo (e i))
    rw [E.compare_command,he]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive
