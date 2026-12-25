module

public import GIReduce.Auxiliary.SingleExponential.Components.Batch
public import Isomorphism.SingleExponential.Auxiliary.Replay.Handles
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Slice

@[expose] public section

/-!
# Replaying an indexed family from its ordered reply prefix

An incomplete prefix determines the next index by its length. The
return computation reads replies only after every request has been
answered. The index type and the parent are allowed to vary together.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {α : Type} {Γ : Context α} {x : α → Node B read}

namespace BatchRAM

abbrev Replies (D : Contract.{u,v} B read c) (Γ : Context α) (b : ∀ i, Batch (x i) c) :=
  Archive.Records Γ (output D) (fun i => (List.finRange (b i).n).map ((b i).job D))

theorem get {b : ∀ i, Batch (x i) c} (h : Replies D Γ b) (j : ∀ i, Fin (b i).n)
    (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => output D ((b i).job D (j i))) := by
  let l := fun i => (List.finRange (b i).n).map ((b i).job D)
  have lt (i) : (j i).val < (l i).length := by
    rw [List.length_map,List.length_finRange]
    exact (j i).isLt
  apply (h.get (fun i => ⟨_,lt i⟩) hj).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_finRange]
  rfl

theorem next {A : Type*} {n : ℕ} (f : Fin n → A) (seen todo : List A)
    (h : (List.finRange n).map f = seen ++ todo) (hne : ¬todo.length = 0) :
    ∃ j : Fin n, j.val = seen.length ∧ todo = f j :: todo.tail := by
  have hn : n = seen.length + todo.length := by
    simpa only [List.length_map,List.length_finRange,List.length_append] using congrArg List.length h
  have lt : seen.length < ((List.finRange n).map f).length := by
    rw [List.length_map,List.length_finRange]
    omega
  have he := List.drop_eq_getElem_cons lt
  rw [List.getElem_map,List.getElem_finRange] at he
  let j : Fin n := ⟨seen.length,by omega⟩
  change _ = f j :: _ at he
  rw [h,List.drop_left] at he
  rw [← List.drop_drop,List.drop_left,List.drop_one] at he
  exact ⟨j,rfl,he⟩

end BatchRAM

theorem HandlesInstruction.batch (E : Encoding D) (b : ∀ i, Batch (x i) c)
    (hn : Num Γ (fun i => (b i).n))
    (send : ∀ {β : Type} (e : β → α) (j : ∀ i, Fin (b (e i)).n),
      Num (Γ.reindex e) (fun i => (j i).val) →
      Word (Γ.reindex e) (fun i => E.input ((b (e i)).job D (j i))))
    (back : ∀ {β : Type} (e : β → α),
      BatchRAM.Replies D (Γ.reindex e) (x := x ∘ e) (fun i => b (e i)) →
      Word (Γ.reindex e) (fun i => verdict (x (e i))
        ((b (e i)).back (fun j => D.probeAnswer (x (e i)) ((b (e i)).issue j))))) :
    HandlesInstruction E Γ x (fun i => (b i).instruction D.Normal) := by
  intro seen todo cut log
  have schedule (i) : (List.finRange (b i).n).map ((b i).job D) = seen i ++ todo i :=
    ((b i).requests D).symm.trans (cut i)
  have remaining : Num Γ (fun i => (todo i).length) := by
    apply (hn.sub log.count).congr
    intro i
    have h := congrArg List.length (schedule i)
    rw [List.length_map,List.length_finRange,List.length_append] at h
    rw [h,Nat.add_sub_cancel_left]
  refine cases_word (bit_isZero remaining) ?_ ?_
  · let e := @Subtype.val α (fun i => (todo i).length = 0)
    have done (i) : todo (e i) = [] := List.length_eq_zero_iff.mp i.property
    have replies : BatchRAM.Replies D (Γ.reindex e) (x := x ∘ e) (fun i => b (e i)) :=
      (log.reindex e).congr fun i => by rw [schedule,done,List.append_nil]
    apply (Replay.tag 0 (back e replies)).congr
    intro i
    rw [done,Encoding.step,Batch.reply]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (todo i).length = 0)
    choose j hj eq using fun i : {i // ¬(todo i).length = 0} =>
      BatchRAM.next _ _ _ (schedule (e i)) i.property
    apply (Replay.tag 1 (send e j ((log.count.reindex e).congr fun i => (hj i).symm))).congr
    intro i
    rw [eq]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive
