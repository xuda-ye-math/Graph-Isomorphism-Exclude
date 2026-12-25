module

public import GITheory.Group.Wilson.Action.Torus.Exponent

@[expose] public section

/-!
# Determinants of distinct positive torus characters

Eliminating one parameter from two characters gives an equation
for the other parameter raised to their determinant. Multiplying
the determinant by its conjugate gives an integer dividing four
for every pair of distinct positive roots. Squaring is injective
since it is the square of the twist.
-/

namespace GI.Wilson.Exponent

def det (u v : Row) : Power := prod u.1 v.2 - prod v.1 u.2

def norm (p : Power) : ℤ := p.1^2 - 2*p.2^2

theorem prod_conj (p : Power) : prod p (p.1,-p.2) = (norm p,0) := by
  simp only [prod,norm]
  congr 1 <;> ring

theorem norm_det_dvd : ∀ i j : Fin 16, i.val < 8 → j.val < 8 → i ≠ j →
    norm (det (row i) (row j)) ∣ 4 := by
  decide

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem eq_one_of_sq (hτ : Twist τ) {a : Fˣ} (h : a^2 = 1) : a = 1 := by
  apply Units.ext
  apply τ.injective
  apply τ.injective
  rw [hτ,hτ,← Units.val_pow_eq_pow_val,h,Units.val_one,one_pow]

theorem eq_one_of_norm (hτ : Twist τ) {p : Power} (hd : norm p ∣ 4)
    {a : Fˣ} (ha : act τ p a = 1) : a = 1 := by
  have h := congrArg (act τ (p.1,-p.2)) ha
  rw [act_prod hτ,prod_conj,act_one] at h
  have hp : a ^ norm p = 1 := by simpa [act] using h
  obtain ⟨k,hk⟩ := hd
  have h4 : a ^ (4 : ℤ) = 1 := by rw [hk,zpow_mul,hp,one_zpow]
  rw [zpow_ofNat,show 4 = 2 * 2 by decide,pow_mul] at h4
  exact eq_one_of_sq hτ (eq_one_of_sq hτ h4)

theorem det_fst (hτ : Twist τ) {u v : Row} {a b : Fˣ}
    (hu : value τ u a b = 1) (hv : value τ v a b = 1) :
    act τ (det u v) a = 1 := by
  have h := congrArg (act τ v.2) hu
  have k := congrArg (act τ u.2) hv
  rw [value,act_mul,act_prod hτ,act_prod hτ,act_one] at h k
  rw [prod_comm v.2 u.2] at k
  rw [det,act_sub,div_eq_one]
  exact mul_right_cancel (h.trans k.symm)

theorem det_snd (hτ : Twist τ) {u v : Row} {a b : Fˣ}
    (hu : value τ u a b = 1) (hv : value τ v a b = 1) :
    act τ (det u v) b = 1 := by
  have h : value τ (v.2,v.1) b a = 1 := by
    rw [value,mul_comm]
    exact hv
  have k : value τ (u.2,u.1) b a = 1 := by
    rw [value,mul_comm]
    exact hu
  have e : det (v.2,v.1) (u.2,u.1) = det u v := by
    simp only [det]
    rw [prod_comm v.2,prod_comm u.2]
  rw [← e]
  exact det_fst hτ h k

theorem value_div (τ : F ≃+* F) (w : Row) (a b c d : Fˣ) :
    value τ w (a/c) (b/d) = value τ w a b / value τ w c d := by
  simp only [value,act_div,div_mul_div_comm]

end GI.Wilson.Exponent
