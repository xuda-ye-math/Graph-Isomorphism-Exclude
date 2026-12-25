module

public import GITheory.Group.Height.AlternatingBound

@[expose] public section

/-!
# Integer square-root prices

The square root is taken after multiplication by the square of the
coefficient. The small argument is exact up to and including the
crossover. A slope test controls drops across the crossover as well.
-/

namespace GI.Height

open GI.CFSG

noncomputable section

def slopeSq : ℕ := 2^880 * Scale.fourth

def cutoff : ℕ := 2^800 * Scale.fourth

def cap (n : ℕ) := min n (Nat.sqrt (slopeSq*n))

def slack (n : ℕ) := multiplier * Scale.floor + cap n / 2

end

theorem slopeSq_eq : slopeSq = 2 ^ (880 + 4 * Scale.shift) := by
  rw [slopeSq, Scale.fourth_eq, pow_add]

theorem cutoff_eq : cutoff = 2 ^ (800 + 4 * Scale.shift) := by
  rw [cutoff, Scale.fourth_eq, pow_add]

theorem slopeSq_ge : 2^880 ≤ slopeSq :=
  Nat.le_mul_of_pos_right _ Scale.fourth_pos

theorem cutoff_ge : 2^800 ≤ cutoff :=
  Nat.le_mul_of_pos_right _ Scale.fourth_pos

theorem floor_cutoff : 2^736 * Scale.floor ≤ cutoff := by
  have := Scale.floor_le_fourth
  unfold cutoff
  omega

theorem cutoff_slope : 2^80 * cutoff ≤ slopeSq := by
  unfold cutoff slopeSq
  omega

theorem cutoff_le_slope : cutoff ≤ slopeSq := by
  have := cutoff_slope
  omega

namespace cap

variable {m n k a : ℕ}

theorem le (n : ℕ) : cap n ≤ n := min_le_left _ _

theorem square (n : ℕ) : cap n ^ 2 ≤ slopeSq*n :=
  Nat.le_sqrt'.mp (min_le_right _ _)

theorem le_iff : a ≤ cap n ↔ a ≤ n ∧ a^2 ≤ slopeSq*n :=
  le_min_iff.trans (and_congr Iff.rfl Nat.le_sqrt')

theorem mono (h : m ≤ n) : cap m ≤ cap n :=
  min_le_min h (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ h))

theorem small (h : n ≤ slopeSq) : cap n = n :=
  le_antisymm (le n) (le_iff.mpr ⟨le_rfl,by rw [pow_two]; exact Nat.mul_le_mul_right _ h⟩)

theorem positive (h : 0 < n) : 0 < cap n := by
  have h1 : cap 1 = 1 := small (by have := slopeSq_ge; omega)
  exact h1.ge.trans (mono h)

theorem above (h : cutoff ≤ n) : cutoff ≤ cap n :=
  (small cutoff_le_slope).ge.trans (mono h)

theorem square_or (n : ℕ) :
    cap n = n ∨ slopeSq*n < (cap n + 1)^2 := by
  rcases le_total n (Nat.sqrt (slopeSq*n)) with h|h
  · exact Or.inl (min_eq_left h)
  · right
    rw [cap,min_eq_right h]
    exact Nat.lt_succ_sqrt' _

theorem lower_square (h : 2^64 ≤ n) : 2^62*n ≤ cap n ^ 2 := by
  rcases square_or n with he|he
  · rw [he,pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hp := positive (show 0 < n by omega)
  have h1 := Nat.pow_le_pow_left (show cap n + 1 ≤ 2*cap n by omega) 2
  rw [mul_pow] at h1
  have := Nat.mul_le_mul_right n slopeSq_ge
  omega

theorem twice (h : m ≤ 2*n) : cap m ≤ 2*(cap n + 1) := by
  rcases square_or n with he|he
  · have := le m
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  have hm := (square m).trans (Nat.mul_le_mul_left slopeSq h)
  rw [mul_left_comm] at hm
  omega

theorem fraction (h : 16*m ≤ 15*n) : 32*cap m ≤ 31*(cap n+1) := by
  rcases square_or n with he|he
  · have := le m
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  have hm := Nat.mul_le_mul_left 16 (square m)
  have hh := Nat.mul_le_mul_left slopeSq h
  rw [mul_left_comm slopeSq 16,mul_left_comm slopeSq 15] at hh
  omega

theorem gap (hn : 0 < n) (he : n = m+k) (h : 3*n*a ≤ k*cap n) :
    cap m + a ≤ cap n := by
  have hk : k ≤ n := by omega
  have hc := le n
  have ha : a ≤ k := Nat.le_of_mul_le_mul_left
    (le_trans (show n*a ≤ 3*n*a by rw [mul_assoc]; omega)
      (h.trans ((Nat.mul_le_mul_left _ hc).trans (mul_comm _ _).le))) (by omega)
  have ha' : a ≤ cap n := Nat.le_of_mul_le_mul_left
    (le_trans (show n*a ≤ 3*n*a by rw [mul_assoc]; omega)
      (h.trans (Nat.mul_le_mul_right _ hk))) (by omega)
  have hm := mono (show m ≤ n by omega)
  apply le_iff.mpr
  refine ⟨by have := le m; omega,?_⟩
  have hu : 3*cap n*a ≤ slopeSq*k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    calc
      _ = (3*n*a)*cap n := by ring
      _ ≤ k*cap n^2 := by rw [pow_two,← mul_assoc]; exact Nat.mul_le_mul_right _ h
      _ ≤ k*(slopeSq*n) := Nat.mul_le_mul_left _ (square n)
      _ = _ := by ring
  conv_rhs => rw [he,Nat.mul_add]
  have hw := Nat.mul_le_mul_right a (show 2*cap m+a ≤ 3*cap n by omega)
  nlinarith [square m]

theorem alternating (hm : 5 ≤ m) : Alternating.raw m ≤ cap (Alternating.orderBits m) :=
  le_iff.mpr ⟨Alternating.raw_le_bits m,
    (Alternating.square hm).trans (Nat.mul_le_mul_right _ (by unfold slopeSq; omega))⟩

end cap
end GI.Height


