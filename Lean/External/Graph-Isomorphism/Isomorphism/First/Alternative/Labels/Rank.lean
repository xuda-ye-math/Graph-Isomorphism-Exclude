module

public import Isomorphism.First.Alternative.Labels.Table
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Counting the last representatives

The order of the quotient list is the order of the last occurrences
of its classes. A class label counts the surviving positions that
still have an occurrence of the requested class to their right.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

variable {n : ℕ} {A : Type} (f : Fin n → A)

def later (y : A) (i : Fin n) := ∃ j, i < j ∧ f j = y

def last (i : Fin n) := ¬ later f (f i) i

theorem ranks [DecidableEq A] (l : List (Fin n))
    (hs : l.Pairwise (· < ·)) (hu : ∀ i ∈ l, ∀ j, i < j → j ∈ l) :
    (∑ i ∈ l.toFinset, mark (last f i)) = (l.map f).dedup.length ∧
    ∀ y ∈ l.map f, (∑ i ∈ l.toFinset, mark (last f i ∧ later f y i)) =
      (l.map f).dedup.idxOf y := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp hs
    have up (j : Fin n) (h : i < j) : j ∈ l :=
      (List.mem_cons.mp (hu i List.mem_cons_self j h)).resolve_left h.ne'
    have hn : i ∉ l.toFinset := fun h =>
      lt_irrefl _ (hi i (List.mem_toFinset.mp h))
    have mem (y : A) : later f y i ↔ y ∈ l.map f := by
      rw [List.mem_map]
      exact exists_congr fun j => and_congr_left' ⟨up j,hi j⟩
    obtain ⟨len,idx⟩ := ih ht (fun a ha j hj => up j ((hi a ha).trans hj))
    rw [List.toFinset_cons,List.map_cons,Finset.sum_insert hn,len,List.dedup_cons']
    by_cases he : f i ∈ l.map f
    · have drop : ¬ last f i := not_not.mpr ((mem _).mpr he)
      rw [ite_eq_left (List.mem_dedup.mpr he)]
      refine ⟨by simp [mark,drop],fun y hy => ?_⟩
      have hy' : y ∈ l.map f := (List.mem_cons.mp hy).elim (fun e => e.symm ▸ he) id
      rw [Finset.sum_insert hn,idx _ hy',mark,ite_eq_right (fun z => drop z.1),zero_add]
    have keep : last f i := mt (mem _).mp he
    rw [ite_eq_right (mt List.mem_dedup.mp he)]
    refine ⟨by simp [mark,keep,add_comm],fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [List.idxOf_cons_self]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : i ≤ k := (Finset.mem_insert.mp hk).elim (fun e => e.ge)
        (fun h => (hi k (List.mem_toFinset.mp h)).le)
      apply (mark_zero _).mpr
      rintro ⟨_,j,hj,eq⟩
      exact he (List.mem_map.mpr ⟨j,up j (hk'.trans_lt hj),eq⟩)
    have ne : f i ≠ y := fun e => he (e.symm ▸ hy)
    rw [List.idxOf_cons_ne _ ne,Finset.sum_insert hn,idx _ hy,
      (mark_one _).mpr ⟨keep,(mem _).mpr hy⟩,add_comm]

theorem last_count [DecidableEq A] :
    (∑ i, mark (last f i)) = ((List.finRange n).map f).dedup.length := by
  simpa only [List.toFinset_finRange] using
    (ranks f (List.finRange n) (List.pairwise_lt_finRange n)
      (fun _ _ _ _ => List.mem_finRange _)).1

theorem last_index [DecidableEq A] (j : Fin n) :
    (∑ i, mark (last f i ∧ later f (f j) i)) =
      ((List.finRange n).map f).dedup.idxOf (f j) := by
  simpa only [List.toFinset_finRange] using
    (ranks f (List.finRange n) (List.pairwise_lt_finRange n)
      (fun _ _ _ _ => List.mem_finRange _)).2 _ (List.mem_map_of_mem (List.mem_finRange j))

end GI.RAM.FrameTable.Labels
