module

public import GITheory.Table.Subset.Basic

@[expose] public section

/-!
# Enumerating sets of bounded size

Recurse on the supplied list and stop the inclusion branch as soon as
the quota is exhausted. Even a very large quota does not cause padding
or increase the depth beyond the length of the input.
-/

namespace GI.Tables.Subset

variable {X : Type*} [DecidableEq X]

def choices : List X → ℕ → List (Finset X)
  | [], _ => [∅]
  | _ :: _, 0 => [∅]
  | x :: xs, k+1 => choices xs (k+1) ++ (choices xs k).map (insert x)

theorem choices_length (xs : List X) (k : ℕ) :
    (choices xs k).length ≤ (xs.length + 1)^k := by
  induction xs generalizing k with
  | nil => simp [choices]
  | cons x xs ih =>
    cases k with
    | zero => simp [choices]
    | succ k =>
      rw [choices,List.length_append,List.length_map,List.length_cons]
      refine (Nat.add_le_add (ih (k+1)) (ih k)).trans ?_
      rw [pow_succ, ← Nat.mul_succ, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem choices_iff {xs : List X} {s : Finset X} {k : ℕ} :
    s ∈ choices xs k ↔ (∀ x ∈ s, x ∈ xs) ∧ s.card ≤ k := by
  induction xs generalizing k s with
  | nil =>
    rw [choices,List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,_⟩
      exact Finset.eq_empty_of_forall_notMem (fun x hx => List.not_mem_nil (h x hx))
  | cons a xs ih =>
    cases k with
    | zero =>
      rw [choices,List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · exact fun h => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2)
    | succ k =>
      rw [choices,List.mem_append,List.mem_map,ih]
      constructor
      · rintro (⟨h,hc⟩|⟨t,ht,rfl⟩)
        · exact ⟨fun x hx => List.mem_cons_of_mem _ (h x hx),hc⟩
        · obtain ⟨h,hc⟩ := ih.mp ht
          refine ⟨?_, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)⟩
          intro x hx
          exact List.mem_cons.mpr ((Finset.mem_insert.mp hx).imp_right (h x))
      · rintro ⟨h,hc⟩
        by_cases ha : a ∈ s
        · right
          refine ⟨s.erase a,ih.mpr ⟨?_,?_⟩,Finset.insert_erase ha⟩
          · intro x hx
            obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
            exact (List.mem_cons.mp (h x hx')).resolve_left hne
          · rw [Finset.card_erase_of_mem ha]
            omega
        · exact .inl ⟨fun x hx => (List.mem_cons.mp (h x hx)).resolve_left
            (by rintro rfl; contradiction),hc⟩

theorem mem_choices (xs : List X) (hx : ∀ x, x ∈ xs) {s : Finset X} {k : ℕ} :
    s ∈ choices xs k ↔ s.card ≤ k :=
  choices_iff.trans (and_iff_right (fun x _ => hx x))

theorem choices_nodup {xs : List X} (hx : xs.Nodup) (k : ℕ) : (choices xs k).Nodup := by
  induction xs generalizing k with
  | nil => simp [choices]
  | cons a xs ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hx
    have fresh {s : Finset X} {i : ℕ} (h : s ∈ choices xs i) : a ∉ s :=
      fun he => ha ((choices_iff.mp h).1 _ he)
    cases k with
    | zero => simp [choices]
    | succ k =>
      rw [choices,List.nodup_append]
      refine ⟨ih hl _,List.Nodup.map_on ?_ (ih hl _),?_⟩
      · intro b hb c hc he
        simpa only [Finset.erase_insert (fresh hb),Finset.erase_insert (fresh hc)] using
          congrArg (fun s : Finset X => s.erase a) he
      · intro b hb c hc he
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
        exact fresh hb (he.symm ▸ Finset.mem_insert_self a s)

end GI.Tables.Subset
