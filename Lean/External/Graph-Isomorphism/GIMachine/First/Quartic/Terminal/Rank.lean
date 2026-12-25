module

public import GITheory.Table.Label.Frontier

@[expose] public section

/-!
# Addresses of target subsets

The first point of the given list is the most significant bit. The
bounded-subset enumeration with the full quota visits exactly the
increasing sequence of these addresses, including the empty mask.
-/

namespace GI.RAM.First.Quartic.Terminal

open GI.Tables GI.Tables.Label.Frontier

variable {X : Type} [DecidableEq X]

def rank : List X → Finset X → ℕ
  | [], _ => 0
  | x :: xs, Y => if x ∈ Y then 2^xs.length + rank xs Y else rank xs Y

theorem rank_lt (xs : List X) (Y : Finset X) : rank xs Y < 2 ^ xs.length := by
  induction xs with
  | nil => simp [rank]
  | cons x xs ih =>
    rw [rank,List.length_cons,pow_succ]
    split <;> omega

theorem rank_ext {xs : List X} {Y Z : Finset X}
    (eq : ∀ x ∈ xs, x ∈ Y ↔ x ∈ Z) : rank xs Y = rank xs Z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rank,rank,ih (fun _ h => eq _ (List.mem_cons_of_mem _ h))]
    simp only [eq x (List.mem_cons_self ..)]

theorem omit_head {x : X} {xs : List X} (hx : x ∉ xs) {k : ℕ}
    {Y : Finset X} (hy : Y ∈ Subset.choices xs k) :
    rank (x :: xs) Y = rank xs Y :=
  ite_eq_right (fun h => hx ((Subset.choices_iff.mp hy).1 x h))

theorem include_head {x : X} {xs : List X} (hx : x ∉ xs) (Y : Finset X) :
    rank (x :: xs) (insert x Y) = 2 ^ xs.length + rank xs Y := by
  rw [rank,ite_eq_left (Finset.mem_insert_self _ _)]
  congr 1
  apply rank_ext
  intro y hy
  rw [Finset.mem_insert]
  exact or_iff_right (show y ≠ x by rintro rfl; contradiction)

theorem addresses {xs : List X} (hn : xs.Nodup) {k : ℕ} (hk : xs.length ≤ k) :
    (Subset.choices xs k).map (rank xs) = List.range (2 ^ xs.length) := by
  induction xs generalizing k with
  | nil => simp [Subset.choices,rank]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hn
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons] at hk
      have low : (Subset.choices xs (k+1)).map (rank (x :: xs)) =
          (Subset.choices xs (k+1)).map (rank xs) :=
        List.map_congr_left (fun _ hy => omit_head hx hy)
      rw [Subset.choices,List.map_append,low,ih hs (by omega),
        List.length_cons,pow_succ,Nat.mul_two,List.range_add,
        ← ih hs (show xs.length ≤ k by omega)]
      simp only [List.map_map,Function.comp_def,include_head hx]

variable {m : ℕ}

def address (Y : Finset (Fin m)) : Fin (2^m) :=
  ⟨rank (List.finRange m) Y, by simpa using rank_lt (List.finRange m) Y⟩

def mask (i : Fin (2^m)) := (masks m).get (i.cast (count m).symm)

theorem mask_rank (i : Fin (2^m)) : address (mask i) = i := by
  have e : (masks m).map (rank (List.finRange m)) = List.range (2 ^ m) := by
    simpa [masks] using addresses (List.nodup_finRange m)
      (k := m) (List.length_finRange (n := m)).le
  have h : i.val < ((masks m).map (rank (List.finRange m))).length := by
    rw [List.length_map,count]
    exact i.isLt
  have q : ((masks m).map (rank (List.finRange m)))[i.val] = i.val := by
    simp only [e,List.getElem_range]
  rw [List.getElem_map] at q
  exact Fin.ext q

theorem address_mask (Y : Finset (Fin m)) : mask (address Y) = Y := by
  obtain ⟨i,hi⟩ := List.get_of_mem (present Y)
  let j := i.cast (count m)
  have hj : mask j = Y := hi
  rw [← hj,mask_rank]

theorem masks_order (m : ℕ) :
    (List.finRange (2^m)).map (mask (m := m)) = masks m := by
  apply List.ext_getElem (by simp [count])
  intro i hi h
  simp only [List.getElem_map,List.getElem_finRange,mask,List.get_eq_getElem,Fin.val_cast]

end GI.RAM.First.Quartic.Terminal
