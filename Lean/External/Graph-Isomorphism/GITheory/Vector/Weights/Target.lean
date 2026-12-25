module

public import GITheory.Group.Primitive.Bounds
public import GITheory.Vector.Selection.Quota
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# The target number of positions in a class

Use positive integral bit lengths directly. A class at value a has
weight equal to the binary length of a per position. The bounds below
also cover a larger than the degree parameter.
-/

namespace GI.Selection

open Primitive

variable {d a t n f : ℕ}

def target (d a : ℕ) := max 1 (d/a)

theorem target_pos (d a : ℕ) : 0 < target d a := le_max_left 1 (d/a)

theorem target_le (hd : 1 ≤ d) (a : ℕ) : target d a ≤ d :=
  max_le hd (Nat.div_le_self _ _)

theorem target_cost (d a : ℕ) : target d a * a ≤ d+a := by
  unfold target
  rcases le_total 1 (d/a) with h|h
  · rw [max_eq_right h]
    exact (Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _)
  · rw [max_eq_left h,one_mul]
    exact Nat.le_add_left _ _

theorem target_ratio (d : ℕ) (ha : 0 < a) : d ≤ target d a * (2*a) := by
  have h := target_pos d a
  have hi : d/a ≤ target d a := le_max_right _ _
  rw [← mul_assoc,mul_comm _ a]
  exact (Nat.lt_mul_div_succ d ha).le.trans (Nat.mul_le_mul_left _ (by omega))

theorem target_entropy (d : ℕ) (ha : 0 < a) :
    Site.quota d (target d a) ≤ 2^(5*(target d a * height a)) := by
  have hp := height_pos a
  have he : 4*(2*a+1) ≤ 2^(5*height a) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (show height a + 3 ≤ 5*height a by omega))
    rw [pow_add]
    have := height_bound a
    omega
  refine (quota_ratio (target_ratio d ha)).trans ((Nat.pow_le_pow_left he _).trans_eq ?_)
  rw [← pow_mul,mul_assoc,mul_comm (height a)]

def sixth := 2^(6^2) * 4
def fullFactor := 200000 * sixth

theorem full_payment (s : Scales) (hd : 2 ≤ s.d) (ha : 0 < a)
    (ht : a ≤ 100000*s.r^2) (hf : target s.d a ≤ f) :
    s.r^4 ≤ fullFactor * (f*height a) := by
  have h1 := (target_ratio s.d ha).trans
    (Nat.mul_le_mul hf (Nat.mul_le_mul_left 2 ht))
  have h2 : s.r^4 * s.r^2 ≤ fullFactor * f * s.r^2 := by
    rw [← pow_add]
    exact (s.r_pow_le hd 6).trans ((Nat.mul_le_mul_left sixth h1).trans_eq
      (by unfold fullFactor; ring))
  exact (Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos s.r_pos)).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (height_pos _)))

end GI.Selection
