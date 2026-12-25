module

public import GIModel.Cost

@[expose] public section

/-!
# G1 and G3. Integer scale estimates

A polynomial in a binary logarithm is bounded by a fixed multiple of the
original quantity. The elementary division argument below makes the constant
explicit. It also removes a logarithmic correction from the I4 stopping test.
-/

namespace GI

namespace Binary

theorem succ_le_pow (x : ℕ) : x + 1 ≤ 2 ^ x :=
  Nat.lt_pow_self (by decide)

/-- Round the logarithm up at a multiplicative cost of at most two. -/
theorem pow_clog_le {x : ℕ} (hx : 1 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  have he := Nat.pow_pred_clog_lt_self 2 hx
  calc
    _ = 2 ^ (Nat.clog 2 x).pred.succ := by
      rw [Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hx)]
    _ = 2 * 2 ^ (Nat.clog 2 x).pred := Nat.pow_succ'
    _ ≤ 2 * x := Nat.mul_le_mul_left _ he.le

/-- Divide the argument by the exponent before applying `y + 1 ≤ 2^y`. -/
theorem polynomial_le (x k : ℕ) : (x + 1) ^ k ≤ 2 ^ (k ^ 2) * 2 ^ x := by
  by_cases hk : k = 0
  · subst k
    simpa using Nat.one_le_pow x 2 (by decide)
  have hquot : x + 1 ≤ k * (x / k + 1) := by
    have hm := Nat.mod_lt x (Nat.pos_of_ne_zero hk)
    have hd := Nat.div_add_mod x k
    rw [Nat.mul_succ]
    omega
  calc
    _ ≤ (2 ^ k * 2 ^ (x / k)) ^ k :=
      Nat.pow_le_pow_left (le_trans hquot
        (Nat.mul_le_mul (Nat.lt_pow_self (by decide)).le (succ_le_pow _))) _
    _ = 2 ^ (k ^ 2) * 2 ^ (x / k * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_two k]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

/-- A self-referential upper bound on a logarithm implies a linear one. -/
theorem absorb {x A B : ℕ} (h : 2 ^ x ≤ 2 ^ A * (x + 1) ^ B) :
    x ≤ A * 2 + (B * 2) ^ 2 := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := x))
  calc
    2 ^ x * 2 ^ x = (2 ^ x) ^ 2 := (Nat.pow_two _).symm
    _ ≤ (2 ^ A * (x + 1) ^ B) ^ 2 := Nat.pow_le_pow_left h _
    _ = 2 ^ (A * 2) * (x + 1) ^ (B * 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 2 ^ (A * 2) * (2 ^ ((B * 2) ^ 2) * 2 ^ x) :=
      Nat.mul_le_mul_left _ (polynomial_le _ _)
    _ = _ := by rw [Nat.pow_add, Nat.mul_assoc]

end Binary

theorem loglogUp_pos (d : ℕ) : 0 < loglogUp d := by
  unfold loglogUp
  omega

theorem loglogUp_mono : Monotone loglogUp := by
  intro d e h
  exact Nat.add_le_add_left (Nat.log_mono_right (Nat.add_le_add_left
    (Nat.log_mono_right (Nat.add_le_add_right h 4)) 1)) 1

theorem budget_mono {C a b n d m e : ℕ} (hn : n ≤ m) (hd : d ≤ e) :
    Budget C a b n d ≤ Budget C a b m e :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (loglogUp_mono hd))))
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn 2) _)

/-- Raising small input degrees internally costs a single absolute prefactor. -/
theorem budget_internal {C a b n d d₀ : ℕ} (h : d₀ ≤ d) :
    Budget C a b n (max 5 d₀) ≤
      Budget (C * 2 ^ (a * 5 * loglogUp 5)) a b n d := by
  unfold Budget
  apply Nat.mul_le_mul_right
  rw [Nat.mul_assoc C, ← Nat.pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rcases le_total 5 d₀ with he | he
  · rw [max_eq_right he]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (loglogUp_mono h))
      (Nat.le_add_left _ _)
  · rw [max_eq_left he]
    exact Nat.le_add_right _ _

namespace Scales

variable (sc : Scales)

theorem r_pos : 0 < sc.r := Nat.clog_pos (by decide) (by omega)

theorem r_pow_le (hd : 2 ≤ sc.d) (k : ℕ) :
    sc.r ^ k ≤ (2 ^ (k ^ 2) * 4) * sc.d := by
  have hr : 2 ^ sc.r ≤ 4 * sc.d := by
    have he := Binary.pow_clog_le (show 1 < sc.d + 2 by omega)
    unfold r
    omega
  calc
    _ ≤ (sc.r + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ 2 ^ (k ^ 2) * 2 ^ sc.r := Binary.polynomial_le _ _
    _ ≤ 2 ^ (k ^ 2) * (4 * sc.d) := Nat.mul_le_mul_left _ hr
    _ = _ := (Nat.mul_assoc _ _ _).symm

theorem P_pos : 0 < sc.P := Nat.pow_pos (by decide)

theorem two_le_P : 2 ≤ sc.P := by
  have hr := sc.r_pos
  exact Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos hr)) _

theorem degree_le_P : sc.d + 2 ≤ sc.P :=
  le_trans (Nat.le_pow_clog (show 1 < 2 by decide) _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem P_le_W_pow (hd : 2 ≤ sc.d) : sc.P ≤ sc.W ^ 64 := by
  unfold P W
  rw [← Nat.pow_mul, Nat.mul_comm sc.d]
  exact Nat.pow_le_pow_right (by decide) (sc.r_pow_le hd 2)

theorem W_le_F : sc.W ≤ sc.F := by
  apply Nat.pow_le_pow_right (by decide)
  simpa using Nat.mul_le_mul_left sc.d (show 1 ≤ loglogUp sc.d from loglogUp_pos _)

theorem P_le_F_pow (hd : 2 ≤ sc.d) : sc.P ≤ sc.F ^ 64 :=
  le_trans (sc.P_le_W_pow hd) (Nat.pow_le_pow_left sc.W_le_F _)

theorem F_pos : 0 < sc.F := Nat.pow_pos (by decide)

end Scales

theorem Size.le_bound (s : Size) :
    16 ≤ s.bound ∧ s.bits ≤ s.bound ∧ s.degree ≤ s.bound ∧
      s.dimension ≤ s.bound ∧ s.characteristic ≤ s.bound := by
  unfold Size.bound
  omega

end GI
