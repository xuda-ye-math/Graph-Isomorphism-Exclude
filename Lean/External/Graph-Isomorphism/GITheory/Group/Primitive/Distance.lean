module

public import GITheory.Group.Primitive.Pairs

@[expose] public section

/-!
# The number of roots distinguishing two letters

For each root, its pair colors partition the letters. Counting how
many of these partitions separate a pair gives an invariant metric.
The average distance dominates the size of a small orbital.
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} [Fintype X] {H : Subgroup (Perm X)} {a b x y : X}

noncomputable def distance (H : Subgroup (Perm X)) (x y : X) :=
  count (fun w => ¬ same H w x y)

theorem distance_zero (H : Subgroup (Perm X)) (x : X) : distance H x x = 0 :=
  count_none (fun _ h => h same_refl)

theorem distance_pos (H : Subgroup (Perm X)) (h : x ≠ y) : 0 < distance H x y :=
  count_pos (x := y) (fun he => h (same_root he))

theorem distance_symm (H : Subgroup (Perm X)) (x y : X) : distance H x y = distance H y x :=
  count_congr (fun _ => not_congr ⟨same_symm,same_symm⟩)

theorem triangle (H : Subgroup (Perm X)) (x y z : X) :
    distance H x z ≤ distance H x y + distance H y z := by
  refine (count_mono ?_).trans (count_union _ _)
  intro w h
  by_cases hx : same H w x y
  · exact Or.inr (fun hy => h (same_trans hx hy))
  · exact Or.inl hx

theorem distance_pair (h : pair H a b x y) : distance H x y = distance H a b := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact (count_equiv g.val (fun w => not_congr (same_move g w a b))).symm

theorem distinguished_row (hp : (action H).Primitive) (hs : 2 * valency H a b ≤ Fintype.card X)
    (w u : X) : valency H a b ≤ count (fun y => ¬ same H w u y) := by
  rw [← row_card hp a b w]
  by_cases h : pair H a b w u
  · have he : count (pair H a b w) = count (same H w u) :=
      count_congr (fun _ => ⟨fun k => pair_trans (pair_symm h) k, pair_trans h⟩)
    rw [← row_card hp a b w, he] at hs
    have ht := count_compl (same H w u)
    rw [he]
    omega
  · exact count_mono (fun _ k hk => h (pair_trans k (pair_symm hk)))

theorem valency_le_max (hp : (action H).Primitive) (hs : 2 * valency H a b ≤ Fintype.card X)
    {m : ℕ} (hm : ∀ u v, distance H u v ≤ m) : valency H a b ≤ m := by
  have := hp.nontrivial
  exact Nat.le_of_mul_le_mul_left
    (incidence (fun w y => ¬ same H w a y) (fun w => distinguished_row hp hs w a)
      (fun y => hm a y)) Fintype.card_pos

end GI.Primitive
