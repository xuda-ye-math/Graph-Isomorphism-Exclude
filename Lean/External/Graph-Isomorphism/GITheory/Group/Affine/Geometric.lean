module

public import GITheory.Group.Affine.Valuation
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Summing prime valuations at the multiples of the order

For a prime ℓ not dividing q, the contributing indices i are the
multiples of d, the order of q modulo ℓ. The constant part of the
valuation costs at most twice the binary logarithm of q^m. The
variable part costs at most the valuation of m!, bounded by m.
-/

namespace GI.Affine

variable {q ℓ d : ℕ}

theorem period_exists (hq : 1 < q) (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ q) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, d ∣ i ↔ ℓ ∣ q^i - 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let a := Units.mk0 (q : ZMod ℓ) (fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine ⟨orderOf a,orderOf_pos _,?_⟩
  intro i
  rw [orderOf_dvd_iff_pow_eq_one,Units.ext_iff,Units.val_pow_eq_pow_val,Units.val_one]
  have he := ZMod.natCast_eq_natCast_iff 1 (q^i) ℓ
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega)),Nat.cast_one,Nat.cast_pow] at he
  exact eq_comm.trans he

theorem valuation_at_period (hq : 1 < q) (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ q)
    (hd : 0 < d) (he : ∀ i, d ∣ i ↔ ℓ ∣ q^i - 1) (i : ℕ) :
    (q^(i+1) - 1).factorization ℓ ≤
      (if d ∣ i+1 then ((q^d)^2 - 1).factorization ℓ else 0) +
      (i+1).factorization ℓ := by
  split
  · rename_i hdiv
    obtain ⟨j,hj⟩ := hdiv
    have hpos : 0 < d*j := by omega
    have hj' : 0 < j := Nat.pos_of_mul_pos_left (show 0 < d*j from hpos)
    have hl := geometric_valuation hℓ (Nat.one_lt_pow hd.ne' hq) hj'
      ((he d).mp dvd_rfl) (fun h => hnd (hℓ.dvd_of_dvd_pow h))
    rw [hj,pow_mul]
    exact hl.trans (Nat.add_le_add_left (valuation_mono hpos (dvd_mul_left j d)) _)
  · rename_i hdiv
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (he _).mpr hdiv)]
    exact Nat.zero_le _

theorem sum_factorial (m ℓ : ℕ) :
    ∑ i ∈ Finset.range m, (i+1).factorization ℓ = m.factorial.factorization ℓ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Nat.add_comm]

theorem period_charge (hq : 1 < q) (hℓ : ℓ.Prime) (hd : 0 < d) (m : ℕ) :
    m / d * ((q^d)^2 - 1).factorization ℓ ≤ 2 * Nat.clog 2 (q^m) := by
  let v := ((q^d)^2 - 1).factorization ℓ
  have hl : 2^v ≤ (q^d)^2 :=
    (Nat.pow_le_pow_left hℓ.two_le _).trans
      ((Nat.le_of_dvd (positive_difference (Nat.one_lt_pow hd.ne' hq)
        (by decide : 0 < 2)) (Nat.ordProj_dvd _ _)).trans (Nat.sub_le _ _))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^v)^(m/d) := by rw [← pow_mul 2 v (m/d),mul_comm (m/d)]
    _ ≤ ((q^d)^2)^(m/d) := Nat.pow_le_pow_left hl _
    _ = (q^(d*(m/d)))^2 := by rw [pow_mul,(pow_right_comm (q^d) 2 _)]
    _ ≤ (q^m)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le m d)) _
    _ ≤ (2^(Nat.clog 2 (q^m)))^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul,mul_comm]

theorem sum_valuation (hq : 1 < q) (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ q) (m : ℕ) :
    ∑ i ∈ Finset.range m, (q^(i+1) - 1).factorization ℓ ≤ 3 * Nat.clog 2 (q^m) := by
  obtain ⟨d,hd,he⟩ := period_exists hq hℓ hnd
  have hu := Finset.sum_le_sum (s := Finset.range m)
    (fun i _ => valuation_at_period hq hℓ hnd hd he i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.card_multiples,
    sum_factorial] at hu
  have h1 := period_charge hq hℓ hd m
  have h2 := (Nat.factorization_factorial_le_div_pred hℓ m).trans (Nat.div_le_self _ _)
  have h3 : m ≤ Nat.clog 2 (q^m) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hq m).trans (Nat.le_pow_clog (by decide) _))
  omega

end GI.Affine
