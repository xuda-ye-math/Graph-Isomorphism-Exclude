module

public import GIReduce.Vector.Affine.Induced.Domain

@[expose] public section

/-!
# The residual index is at most a fixed power of 2^D

The factorial of a nonretained alternating degree has logarithm at
most a constant times √R log² R. There are only logarithmically many
slots. Use √R log³ R ≤ R + log⁶ R, then absorb the sixth power.
-/

namespace GI.Vector.Affine.Price

open GI.Tables GI.Faithful GI.Faithful.Inflated GI.Vector.Affine.Frame

variable {d a k m s n D : ℕ}

def growth (D : ℕ) := 2 ^ ((Scales.mk D).r ^ 2 * (D+2).sqrt)

def feePower (a k : ℕ) :=
  (max (max (max (abelianPower k) (1+max 33 a) + 1) 50 + 1) 1 + 1) + (max (2*k) 1 + 1)

def indexPower (a k : ℕ) := (2^(6^2)*4+2) * (feePower a k * (2*k))

theorem growth_ge (D : ℕ) : (Scales.mk D).P ≤ growth D :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _
    (Nat.sqrt_pos.mpr (Nat.succ_pos _)))

theorem base (D : ℕ) : smallLetters (D+2) ≤ 2^(5*(Scales.mk D).r^2) := by
  have hr := (Scales.mk D).r_pos
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (D+2)
  have hz : smallLetters (D+2) ≤ 16*(D+2) := by
    have := Nat.sqrt_le_self (D+2)
    unfold smallLetters
    omega
  refine hz.trans ((Nat.mul_le_mul_left _ hp).trans ?_)
  change 2^4 * 2^(Scales.mk D).r ≤ _
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (Scales.mk D).r
  omega

theorem factorial (D : ℕ) : (smallLetters (D+2)).factorial ≤ growth D ^ 50 := by
  have hr := Nat.sqrt_pos.mpr (show 0 < D+2 by omega)
  have h : smallLetters (D+2) ≤ 10*(D+2).sqrt := by unfold smallLetters; omega
  refine (Nat.factorial_le_pow _).trans
    ((Nat.pow_le_pow_left (base D) _).trans ((Nat.pow_le_pow_right (Nat.two_pow_pos _) h).trans ?_))
  rw [growth,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_of_eq (by ring)

theorem fee (hd : d ≤ D) (hm : m ≤ (D+2)^k) :
    unitFee d a (D+2) m ≤ growth D ^ feePower a k := by
  have h₂ := (Scales.mk D).two_le_P.trans (growth_ge _)
  have hp : (Scales.mk d).P ≤ growth D := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 2)) _)) (growth_ge D)
  have ht := (abelian hm).trans (Nat.pow_le_pow_left (growth_ge _) _)
  have hs := (square hm).trans (Nat.pow_le_pow_left ((Scales.mk D).degree_le_P.trans (growth_ge _)) _)
  exact Size.mul (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ ht
    (Size.mul (Size.one h₂) (Nat.pow_le_pow_left hp (max 33 a)))) (factorial D))
    (Size.one h₂)) (Size.plus h₂ hs (Size.one (by omega : 1 ≤ growth D)))

theorem absorb (hD : 2 ≤ D) :
    (Scales.mk D).r ^ 3 * (D+2).sqrt ≤ D*(2^(6^2)*4+2) := by
  have hc (x y : ℕ) : x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  refine (hc _ _).trans ?_
  rw [← pow_mul,sq (Nat.sqrt _),Nat.mul_add,Nat.mul_comm D (2^(6^2)*4)]
  exact Nat.add_le_add ((Scales.mk D).r_pow_le hD 6) ((Nat.sqrt_le _).trans (by omega))

theorem index (hd : d ≤ D) (hD : 2 ≤ D) (hm : m ≤ (D+2)^k) :
    indexBound d a (D+2) m ≤ (Scales.mk D).W ^ indexPower a k := by
  have h₂ := (Scales.mk D).two_le_P.trans (growth_ge _)
  refine (Nat.pow_le_pow_left (fee (a := a) hd hm) _).trans
    ((Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < growth D)) (logarithm hm)).trans ?_)
  rw [growth,Scales.W,← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [indexPower,← Nat.mul_assoc D]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (absorb hD))
  exact le_of_eq (by ring)

end GI.Vector.Affine.Price
