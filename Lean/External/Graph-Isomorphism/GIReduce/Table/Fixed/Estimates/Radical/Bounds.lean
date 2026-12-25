module

public import GIReduce.Table.Fixed.Estimates.Radical.Restriction
public import GIReduce.Table.Fixed.Estimates.Radical.Price

@[expose] public section

/-!
# Uniform label bounds for the radical quotient

The point degree is polynomial in P and the logarithm of the ambient
size. Only the local allowance changes if the automorphism bound is
obtained by squaring the logarithm of the group order.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.Tables.Label GI.Bound

variable {d k n a N b m t C e : ℕ} {x : ImageTask d k}

def auxiliaryCap (a : ℕ) : Monomial := ⟨sparseExponent a 0,6⟩

def areaExponent := 157 + 120 * 3

def areaCap (a : ℕ) : Monomial := ⟨(sparseExponent a 0 + 2) * 3,areaExponent⟩

def fourthCap (a : ℕ) : Monomial := ⟨(sparseExponent a 0) ^ 2 * 3,areaExponent⟩

theorem points (hn : 16 ≤ N) (hb : b ≤ N) :
    13 * Nat.clog 2 b * ((Scales.mk d).P ^ sparseExponent a 0 + 2) + 1 ≤
      (auxiliaryCap a).eval (Scales.mk d).P (Nat.clog 2 N + 1) := by
  let p := (Scales.mk d).P ^ sparseExponent a 0
  let l := Nat.clog 2 N
  have hp : 2 ≤ p := (Scales.mk d).two_le_P.trans
    (Nat.le_self_pow (by unfold sparseExponent; omega) _)
  have hl : 1 ≤ l := Nat.clog_pos (by decide) (by omega)
  have h₁ : 26 * Nat.clog 2 b + 1 ≤ (l + 1) ^ 6 := by
    have ht := Nat.clog_mono_right 2 hb
    have hh := Nat.pow_le_pow_left (show 2 ≤ l + 1 by omega) 5
    have hu := Nat.mul_le_mul_right (l + 1) (le_trans (by decide : 26 ≤ 2^5) hh)
    rw [pow_succ]
    exact le_trans (by unfold l at *; omega) hu
  change 13 * _ * (p + 2) + 1 ≤ p * (l + 1) ^ 6
  apply le_trans _ (Nat.mul_le_mul_left p h₁)
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (show p + 2 ≤ 2 * p by omega))
    (show 1 ≤ p by omega))
  rw [Nat.mul_add p,Nat.mul_one]
  exact le_of_eq (by congr 1; rw [show 26 = 13 * 2 from rfl]; ac_rfl)

theorem clusters (hn : 16 ≤ N) (hm : m ≤ 26 * Nat.clog 2 N + 1) :
    2 ^ (3 * m) ≤ N ^ 157 := by
  have hl := (Binary.pow_clog_le (show 1 < N by omega)).trans
    (Size.mul (Size.one (show 2 ≤ N by omega)) (Size.one le_rfl))
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 * m ≤ Nat.clog 2 N * 78 + 3 by omega))
  rw [Nat.pow_add,Nat.pow_mul]
  have he := Nat.pow_le_pow_left hl 78
  rw [← Nat.pow_mul N] at he
  exact Size.mul he (Size.one (show 2 ^ 3 ≤ N by omega))

theorem active (hn : 16 ≤ N) (hl : n ≤ N ^ 4) :
    2 ^ (20 * (1 + Nat.clog 2 n)) ≤ N ^ 120 := by
  have hh : 1 < N ^ 4 := lt_of_lt_of_le (by omega : 1 < N) (Nat.le_self_pow (by decide) _)
  have he := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.clog_mono_right 2 hl)).trans
    ((Binary.pow_clog_le hh).trans (Size.mul (Size.one (show 2 ≤ N by omega)) le_rfl))
  have hw : 2 ^ (1 + Nat.clog 2 n) ≤ N ^ 6 := by
    rw [Nat.pow_add]
    exact Size.mul (Size.one (show 2 ^ 1 ≤ N by omega)) he
  rw [mul_comm 20,Nat.pow_mul]
  exact (Nat.pow_le_pow_left hw _).trans (by rw [← Nat.pow_mul])

theorem area (hn : 16 ≤ N) (hl : n ≤ N ^ 4) (hm : m ≤ 26 * Nat.clog 2 N + 1)
    (ht : 2 ^ t ≤ C ^ e) : allowance m (localWidth n t) ≤ C ^ (e*3) * N ^ areaExponent := by
  have hu : 2 ^ localWidth n t ≤ C ^ e * N ^ 120 := by
    unfold localWidth
    rcases le_total t (20 * (1 + Nat.clog 2 n)) with h|h
    · rw [max_eq_right h]
      exact (active hn hl).trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le
        (Nat.pow_pos (by decide : 0 < 2)) ht))
    rw [max_eq_left h]
    exact ht.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  rw [allowance,Nat.pow_add,mul_comm 3 (localWidth _ _),Nat.pow_mul 2 (localWidth _ _)]
  apply le_trans (Nat.mul_le_mul (clusters hn hm) (Nat.pow_le_pow_left hu 3))
  rw [mul_pow,← Nat.pow_mul,← Nat.pow_mul,
    areaExponent,Nat.pow_add]
  exact le_of_eq (mul_left_comm _ _ _)

theorem narrow_le : 2 ^ narrow d a ≤ (Scales.mk d).P ^ (sparseExponent a 0 + 2) := by
  have hp := (Scales.mk d).two_le_P
  have ht := hp.trans (Nat.le_self_pow (show sparseExponent a 0 + 1 ≠ 0 by omega) _)
  exact (Binary.pow_clog_le ht).trans ((Nat.mul_le_mul_right _ hp).trans (pow_succ' _ _).ge)

end GI.Tables.Fixed.Radical
