module

public import GITheory.Group.Height.Slack

@[expose] public section

/-!
# Paying for the layers below a large simple factor

The position image on a single factor is trivial. In type I the
permitted outer cost is at most sixteen times the square root of
the order weight. The other branch pays for the upper quotient in
parallel, regardless of the size of its solvable part.
-/

namespace GI.Height.Giant

variable {t x a q m e : ℕ}

/-- The total number of peeled abelian layers, allowing a central
step before the first noncentral one and after each such step. -/
def Steps (x a q : ℕ) := q * x.sqrt ≤ 4*a + x.sqrt

theorem Steps.mono {b : ℕ} (hq : Steps x a q) (hab : a ≤ b) : Steps x b q :=
  hq.trans (by omega)

theorem Steps.bound (hq : Steps x a q) (hx : 0 < x) : q ≤ 4*a+1 := by
  by_cases h : q ≤ 1
  · omega
  have hp := Nat.sqrt_pos.mpr hx
  have hu := Nat.mul_le_mul_left (q-1) hp
  have he : (q-1)*x.sqrt = q*x.sqrt-x.sqrt := by rw [Nat.sub_mul,one_mul]
  unfold Steps at hq
  omega

private theorem product_lower (ht : cutoff ≤ t) (hx : 15*t ≤ 16*x) :
    16384*t ≤ cap t*x.sqrt := by
  have hp : 0 < x.sqrt := Nat.sqrt_pos.mpr (by have := cutoff_ge.trans ht; omega)
  have hb : t ≤ 8*x.sqrt^2 := by
    have hh := Nat.pow_le_pow_left (show x.sqrt.succ ≤ 2*x.sqrt by omega) 2
    rw [mul_pow] at hh
    have := Nat.lt_succ_sqrt' x
    omega
  have hh := Nat.mul_le_mul (cap.lower_square (show 2^64 ≤ t by have := cutoff_ge.trans ht; omega)) hb
  rw [mul_assoc,← pow_two,mul_left_comm _ 8] at hh
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,mul_pow]
  omega

theorem Steps.drop (hq : Steps x a q) (ht : cutoff ≤ t) (hx : 15*t ≤ 16*x)
    (he : t = x+a) (hi : t ≤ 2^20*a^2) : cap x + (q+2) ≤ cap t := by
  have hp := product_lower ht hx
  have hs : x.sqrt ≤ 1024*a := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.le_sqrt'.mp le_rfl).trans (by omega)
  have hb : (q+2)*x.sqrt ≤ 3076*a := by
    rw [add_mul]
    unfold Steps at hq
    omega
  apply cap.gap (by have := cutoff_ge.trans ht; omega) he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x.sqrt by
    exact Nat.sqrt_pos.mpr (by have := cutoff_ge.trans ht; omega))
  calc
    _ = 3*t*((q+2)*x.sqrt) := by ring
    _ ≤ 3*t*(3076*a) := Nat.mul_le_mul_left _ hb
    _ = 9228*t*a := by ring
    _ ≤ cap t*x.sqrt*a := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem Steps.simple (hq : Steps x a q) (ht : cutoff ≤ t) (hx : 15*t ≤ 16*x)
    (he : t = x+a) (hi : t ≤ 2^20*a^2) (ho : e = 0 ∨ (x < cutoff ∧ e^2 ≤ 256*x)) :
    q + (multiplier * cap x + e) + 1 ≤ multiplier * cap t := by
  rcases ho with rfl|⟨hs,ho⟩
  · have := hq.drop ht hx he hi
    unfold multiplier
    omega
  have hsmall : t ≤ slopeSq := by have := cutoff_slope; omega
  rw [cap.small hsmall,cap.small (show x ≤ slopeSq by omega)]
  have hq' := hq.bound (by have := cutoff_ge.trans ht; omega)
  have hb : e ≤ 16384*a := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    omega
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hi
    have := cutoff_ge.trans ht
    omega
  unfold multiplier
  omega

theorem Steps.quotient (hq : Steps x a q) (ht : cutoff ≤ t) (hx : 15*t ≤ 16*x)
    (he : t = x+a) (hi : t ≤ 2^20*a^2) (hm : m ≤ 2*t) :
    q + (1+(multiplier * cap a + slack m)) + 1 ≤ multiplier * cap t := by
  have hb := hq.drop ht hx he hi
  have hs : 2*cap a ≤ cap t+1 := by
    rcases cap.square_or t with h|h
    · have := cap.le a
      omega
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ (cap.square a)).trans
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ (show 2^2*a ≤ t by omega)).trans h.le
  have hl := cap.above ht
  have hu := cap.twice hm
  have := floor_cutoff.trans hl
  have := GI.CFSG.Scale.floor_ge
  unfold slack multiplier
  omega

end GI.Height.Giant


