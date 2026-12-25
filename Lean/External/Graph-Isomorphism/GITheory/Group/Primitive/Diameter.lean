module

public import GITheory.Group.Primitive.Crossing

@[expose] public section

/-!
# Packing neighborhoods along the range of distances

If one color has distance d, every step of that color changes distance
from a fixed root by at most d. Connectivity supplies letters near every
intermediate distance. Letters chosen at intervals of 4d have disjoint
out-neighborhoods. Together with the crossing count this gives a
quadratic upper bound for the largest distance.
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} [Fintype X] {H : Subgroup (Perm X)} {a b : X}

theorem count_at_most_one {P : X → Prop} (h : ∀ x, P x → ∀ y, P y → x = y) :
    count P ≤ 1 := by
  by_cases he : ∃ x, P x
  · obtain ⟨x,hx⟩ := he
    exact (count_mono (Q := fun y => y = x) (fun y hy => h y hy x hx)).trans (count_eq x).le
  · exact (count_none (fun x hx => he ⟨x,hx⟩)).le.trans (Nat.zero_le _)

theorem threshold (hp : (action H).Primitive) (hab : a ≠ b)
    (w v : X) {k : ℕ} (hk : k ≤ distance H w v) :
    ∃ x, k ≤ distance H w x ∧ distance H w x ≤ k + distance H a b := by
  by_cases he : k = 0
  · exact ⟨w, by rw [he,distance_zero], by rw [distance_zero]; exact Nat.zero_le _⟩
  by_contra hnone
  have step (x y : X) (hd : distance H x y = distance H a b)
      (hx : distance H w x < k) : distance H w y < k := by
    by_contra! hy
    exact hnone ⟨y,hy,(triangle H w x y).trans (Nat.add_le_add hx.le hd.le)⟩
  have hc := pair_constant hp hab (fun x => distance H w x < k)
    (fun x y h => ⟨step x y (distance_pair h),
      step y x ((distance_symm H y x).trans (distance_pair h))⟩) w v
  exact hk.not_gt (hc.mp (by rw [distance_zero]; exact Nat.pos_of_ne_zero he))

theorem diameter (hp : (action H).Primitive) (hab : a ≠ b) (w v : X) :
    distance H w v ≤ 16 * (distance H a b)^2 := by
  let d := distance H a b
  let r := valency H a b
  have hd : 0 < d := distance_pos H hab
  by_contra! hlarge
  let I := Fin (4*d+1)
  have hth (i : I) : ∃ x, 4*d*i.val ≤ distance H w x ∧ distance H w x ≤ 4*d*i.val+d := by
    have hi : i.val ≤ 4*d := Nat.le_of_lt_succ i.isLt
    apply threshold hp hab w v
    exact (Nat.mul_le_mul_left _ hi).trans ((show 4*d*(4*d) = 16*d^2 by ring).le.trans hlarge.le)
  choose x hx using hth
  let R := fun (i : I) (y : X) => pair H a b (x i) y
  have hsep (i j : I) (y : X) (hi : R i y) (hj : R j y) : j.val ≤ i.val := by
    have hxy : distance H (x i) (x j) ≤ d+d :=
      (triangle H (x i) y (x j)).trans (Nat.add_le_add (distance_pair hi).le
        ((distance_symm H y (x j)).trans (distance_pair hj)).le)
    have he := (hx j).1.trans ((triangle H w (x i) (x j)).trans (Nat.add_le_add (hx i).2 hxy))
    by_contra! hlt
    have hh := Nat.mul_le_mul_left (4*d) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hh
    omega
  have hcol (y : X) : count (fun i => R i y) ≤ 1 :=
    count_at_most_one (fun i hi j hj => Fin.ext
      (le_antisymm (hsep j i y hj hi) (hsep i j y hi hj)))
  have hpack := incidence R (a := r) (fun _ => (row_card hp _ _ _).symm.le) hcol
  rw [Fintype.card_fin, mul_one, add_mul, one_mul] at hpack
  have he : Fintype.card X - 1 ≤ 2 * d * r := by
    rw [mul_right_comm]
    exact valency_distance hp hab
  have hr : 0 < r := count_pos (x := b) same_refl
  rw [mul_assoc] at he
  rw [mul_assoc] at hpack
  have hpos := Nat.mul_pos hd hr
  omega

theorem fourth_root (hp : (action H).Primitive) (hnd : ¬ Double H) (hab : a ≠ b) :
    Fintype.card X ≤ 513 * (distance H a b)^4 := by
  obtain ⟨x,y,hxy,hs⟩ := small_pair hp hnd
  have hle := valency_le_max hp hs (diameter hp hab)
  have h := (valency_distance hp hxy).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (diameter hp hab x y))
  rw [show 2 * (16 * (distance H a b)^2) * (16 * (distance H a b)^2) =
    512 * (distance H a b)^4 by ring] at h
  have hpos : 0 < (distance H a b)^4 := Nat.pow_pos (distance_pos H hab)
  omega

end GI.Primitive
