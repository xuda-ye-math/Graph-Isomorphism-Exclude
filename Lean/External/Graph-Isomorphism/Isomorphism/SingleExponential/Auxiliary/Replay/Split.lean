module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Return

@[expose] public section

/-!
# Replaying the list of normalization translates

The number of returned records indexes the next child. Only a complete
ordered tape is unwrapped into the stream for the numbered coset merger.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α} {x : α → Node B read}

theorem unroll {J : Type*} {f : J → Bits} {xs : α → List J} (h : Archive.Records Γ f xs) :
    Word Γ (fun i => Codec.nat.put (xs i).length ++ (xs i).flatMap f) := by
  let n := fun i => (xs i).length
  have rows := (h.liftFin n).get Sigma.snd (Num.finIndex Γ n)
  apply h.count.put.append
  apply (Word.tabulateFin h.count (f := fun i j => f ((xs i).get j)) rows).congr
  intro i
  change (List.ofFn (fun j : Fin (xs i).length => f ((xs i)[j.val]))).flatten = _
  rw [List.ofFn_getElem_eq_map (xs i) f,List.flatMap_def]

theorem split_merge (v : Visible E Γ x) (b : ∀ i, Split (x i).frame)
    (h : Archive.Records Γ (output D) (fun i => D.comparisons (x i) (.inl (b i)))) :
    Word Γ (fun i => Solvable.reply (action (read (x i).p)) (D.combined (x i) (b i))) := by
  let reply : ∀ i, Frame B (read (x i).p) → Option (GeneratorCoset (read (x i).p).G) :=
    fun i y => D.result ((x i).change y)
  apply merge (fun i => read (x i).p) (fun i => action (read (x i).p))
    (fun i => faithful (read (x i).p)) v.degree (fun i => (b i).expand.map (reply i))
  apply (unroll h).congr
  intro i
  simp only [Contract.comparisons,List.length_map,List.flatMap_map]
  rfl

theorem split (v : Visible E Γ x) (b : ∀ i, Split (x i).frame)
    (list : Archive.Records Γ E.input (fun i => D.comparisons (x i) (.inl (b i))))
    (seen todo : α → List D.Job)
    (cut : ∀ i, D.comparisons (x i) (.inl (b i)) = seen i ++ todo i)
    (log : Archive.Records Γ (output D) seen) :
    Word Γ (fun i => E.next (x i) (.inl (b i)) (todo i)) := by
  have remaining : Num Γ (fun i => (todo i).length) := by
    apply (list.count.sub log.count).congr
    intro i
    rw [cut,List.length_append,Nat.add_sub_cancel_left]
  refine cases_word (bit_isZero remaining) ?_ ?_
  · let e := @Subtype.val α (fun i => (todo i).length = 0)
    have hn : ∀ i, todo (e i) = [] := fun i => List.length_eq_zero_iff.mp i.property
    have done := split_merge (v.reindex e) (fun i => b (e i))
      ((log.reindex e).congr fun i => by
        change seen (e i) = D.comparisons (x (e i)) (.inl (b (e i)))
        rw [cut,hn,List.append_nil])
    apply (Replay.tag 0 done).congr
    intro i
    rw [hn i]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (todo i).length = 0)
    have cut' : ∀ i, ∃ y l, todo (e i) = y :: l :=
      fun i => List.exists_cons_of_ne_nil (mt List.length_eq_zero_iff.mpr i.property)
    choose y l eq using cut'
    have child := (list.reindex e).read (log.count.reindex e) y l (by
      intro i
      simp only [Function.comp_apply,cut,eq,List.drop_left])
    apply (Replay.tag 1 child).congr
    intro i
    rw [eq i]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive
