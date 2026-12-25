module

public import GIReduce.Table.Fixed.Joint.Width

@[expose] public section

/-!
# Common label bounds

For a short power the two copies have at most six times the binary
logarithm of N clusters. For a numbered simple group, the only other
factor in the label expansion is its local automorphism order, rounded
up to a power of two. Natural letters can use the larger exponent
below to cover their active sets.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Bound GI.Tables.Label

variable {H P : Type} [Group H] [Group P] {d k a b N e : ℕ}
    {E : Extension d H P} {τ : RightAction H (Fin k)} {i : Fin k}

def exponent := 36 + (6 * 20) * 3

def auxiliaryCap (e : ℕ) : Monomial := ⟨e,4⟩

def areaCap (e : ℕ) : Monomial := ⟨(e+1)*3,exponent⟩

structure Shape (z : Labelling E τ i) (N e : ℕ) : Prop where
  degree : z.n ≤ (auxiliaryCap e).eval (Scales.mk d).P (Nat.clog 2 N + 1)
  area : allowance z.m z.width ≤ (areaCap e).eval (Scales.mk d).P N

namespace Shape

theorem points (hn : 16 ≤ N) (ha : a ≤ 3 * Nat.clog 2 N) (hb : b ≤ (Scales.mk d).P ^ e) :
    2 * (a * b) ≤ (auxiliaryCap e).eval (Scales.mk d).P (Nat.clog 2 N + 1) := by
  have hl := Nat.clog_pos (by decide : 1 < 2) (show 1 < N by omega)
  have hh := Nat.pow_le_pow_left (show 2 ≤ Nat.clog 2 N + 1 by omega) 3
  have he := Nat.mul_le_mul_right (Nat.clog 2 N + 1) (le_trans (by decide : 6 ≤ 2 ^ 3) hh)
  rw [← Nat.mul_assoc,Nat.mul_comm _ b,auxiliaryCap,Monomial.eval]
  apply Nat.mul_le_mul hb
  rw [Nat.pow_succ]
  exact le_trans (by omega) he

theorem clusters (hn : 16 ≤ N) (ha : a ≤ 3 * Nat.clog 2 N) : 2 ^ (3 * (2 * a)) ≤ N ^ 36 := by
  have hh := Binary.pow_clog_le (show 1 < N by omega)
  have hl := hh.trans (Size.mul (Size.one (show 2 ≤ N by omega)) (Size.one le_rfl))
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 * (2 * a) ≤ Nat.clog 2 N * 18 by omega))
  rw [Nat.pow_mul]
  apply le_trans (Nat.pow_le_pow_left hl _)
  rw [← Nat.pow_mul]

theorem sparse (hn : 16 ≤ N) (ha : a ≤ 3 * Nat.clog 2 N) (he : 1 ≤ e) :
    allowance (2 * a) (Nat.clog 2 ((Scales.mk d).P ^ e)) ≤ (areaCap e).eval (Scales.mk d).P N := by
  have hp := (Scales.mk d).two_le_P
  have ht := hp.trans (Nat.le_self_pow (show e ≠ 0 by omega) _)
  have hl := (Binary.pow_clog_le ht).trans (Nat.mul_le_mul_right _ hp)
  rw [← Nat.pow_succ'] at hl
  rw [allowance,Nat.pow_add,Nat.mul_comm 3 (Nat.clog _ _),Nat.pow_mul 2 (Nat.clog _ _),
    Nat.mul_comm,areaCap,Monomial.eval]
  change _ ≤ (Scales.mk d).P ^ ((e+1)*3) * N ^ exponent
  rw [Nat.pow_mul (Scales.mk d).P (e+1) 3]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _)
    ((clusters hn ha).trans (Nat.pow_le_pow_right (by omega) (by decide : 36 ≤ exponent)))

private theorem product {x y i j : ℕ} (hx : x ≤ N ^ i) (hy : y ≤ N ^ j) :
    x * y ^ 3 ≤ N ^ (i + j * 3) := by
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul hx (Nat.pow_le_pow_left hy _)

theorem letters {t : ℕ} (hn : 16 ≤ N) (ha : a ≤ 3 * Nat.clog 2 N)
    (ht : 1 < t) (hs : t ≤ N ^ 4) :
    allowance (2 * a) (20 * (1 + Nat.clog 2 t)) ≤ (areaCap e).eval (Scales.mk d).P N := by
  have h₂ : 2 ≤ N := by omega
  have hh := (Binary.pow_clog_le ht).trans (Size.mul (Size.one h₂) hs)
  have hl : 2 ^ (1 + Nat.clog 2 t) ≤ N ^ 6 := by
    rw [Nat.pow_add]
    exact Size.mul (Nat.pow_le_pow_left h₂ 1) hh
  have hw := Nat.pow_le_pow_left hl 20
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (1 + Nat.clog 2 t)] at hw
  rw [allowance,Nat.pow_add,Nat.mul_comm 3 (20 * _),Nat.pow_mul 2 (20 * _)]
  apply le_trans _ (Nat.le_mul_of_pos_left (N ^ exponent) (Nat.pow_pos (Scales.mk d).P_pos))
  unfold exponent
  exact product (clusters hn ha) hw

end Shape

end GI.Tables.Fixed.Joint
