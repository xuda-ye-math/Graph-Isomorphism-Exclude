module

public import GITheory.Group.Cover
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-!
# The subgroup preserving a partition into colors

List all transpositions within equal-color classes. Multiplication by a
suitable listed swap fixes another moved point of a color-preserving
permutation. This gives elementary generators even when some classes are
singletons or there are no rows.
-/

namespace GI.Tables

open Equiv

variable {n : ℕ}

def swaps (n : ℕ) : List (Perm (Fin n)) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (Equiv.swap i)

theorem swap_mem (i j : Fin n) : Equiv.swap i j ∈ swaps n :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

theorem swaps_length (n : ℕ) : (swaps n).length = n ^ 2 := by
  simp [swaps, List.length_flatMap, List.map_const', List.sum_replicate, Nat.pow_two]

def preserves (c : Fin n → ℕ) (g : Perm (Fin n)) : Bool :=
  decide (∀ i, c (g i) = c i)

def colorGroup (c : Fin n → ℕ) :=
  (RightAction.ofPerm (MonoidHom.id (Perm (Fin n)))).colorStabilizer c

variable (c : Fin n → ℕ)

theorem color_iff (g : Perm (Fin n)) : g ∈ colorGroup c ↔ ∀ i, c (g i) = c i := by
  rw [colorGroup, RightAction.mem_colorStabilizer]
  change (∀ i, c i = c (g⁻¹ i)) ↔ _
  constructor
  · intro h i
    simpa using h (g i)
  · intro h i
    simpa using h (g⁻¹ i)

def colorSwaps : List (Perm (Fin n)) := (swaps n).filter (preserves c)

theorem colorSwaps_length : (colorSwaps c).length ≤ n ^ 2 :=
  le_trans (List.length_filter_le _ _) (swaps_length n).le

theorem swap_inside {i j : Fin n} (h : c i = c j) :
    Equiv.swap i j ∈ colorSwaps c := by
  refine List.mem_filter.mpr ⟨swap_mem _ _, ?_⟩
  rw [preserves, decide_eq_true_eq]
  intro x
  rw [Equiv.swap_apply_def]
  split
  · subst x
    exact h.symm
  split
  · subst x
    exact h
  rfl

theorem color_generators : listGroup (colorSwaps c) = colorGroup c := by
  have hle : listGroup (colorSwaps c) ≤ colorGroup c := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    exact (color_iff _ _).mpr (of_decide_eq_true (List.mem_filter.mp hg).2)
  apply le_antisymm hle
  intro g hg
  induction he : g.support.card using Nat.strong_induction_on generalizing g with
  | ind k ih =>
    by_cases ho : g = 1
    · subst g
      exact Subgroup.one_mem _
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Equiv.Perm.support_eq_empty_iff.mp ho)
    let τ := Equiv.swap i (g i)
    have ht : τ ∈ listGroup (colorSwaps c) :=
      Subgroup.subset_closure (swap_inside c ((color_iff c g).mp hg i).symm)
    have hm : (τ * g).support.card < k := by
      rw [← he]
      exact Equiv.Perm.card_support_swap_mul (Equiv.Perm.mem_support.mp hi)
    have hh := ih _ hm ((colorGroup c).mul_mem (hle ht) hg) rfl
    exact (listGroup (colorSwaps c)).mul_mem_cancel_left ht |>.mp hh

theorem swaps_generate (n : ℕ) : listGroup (swaps n) = ⊤ := by
  apply top_unique
  intro g _
  have hg : g ∈ colorGroup (fun _ : Fin n => 0) := (color_iff _ _).mpr fun _ => rfl
  rw [← color_generators] at hg
  exact (show listGroup (colorSwaps (fun _ : Fin n => 0)) ≤ listGroup (swaps n) from
    Subgroup.closure_mono (fun _ h => (List.mem_filter.mp h).1)) hg

end GI.Tables
