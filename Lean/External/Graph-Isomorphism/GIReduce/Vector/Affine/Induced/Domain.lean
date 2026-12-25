module

public import GIReduce.Vector.Affine.Induced.Solver

@[expose] public section

/-!
# The combined short domain

Let R = D+2 and m ≤ R^k. The number of factors is logarithmic in m.
The abelian automorphism orbit has size at most 2 raised to a fixed
multiple of the square of the binary length of R.
-/

namespace GI.Vector.Affine.Price

open GI.Tables GI.Faithful GI.Faithful.Inflated GI.Vector.Affine.Frame

variable {d a k m s n D : ℕ}

def abelianPower (k : ℕ) := (2*k)*(2*k+1)

def unitPower (a k : ℕ) := max (max (max (abelianPower k) (max 33 a)+1) 1 + 1) 1 + 1

def domainPower (a k : ℕ) :=
  max (max k (k+(2*k + unitPower a k))+1) (1+k)

theorem square (hm : m ≤ (D+2)^k) : m^2 ≤ (D+2)^(2*k) := by
  rw [mul_comm 2,pow_mul]
  exact Nat.pow_le_pow_left hm _

theorem binary (hm : m ≤ (D+2)^k) :
    m^2 ≤ 2^((Scales.mk D).r * (2*k)) := by
  rw [pow_mul]
  exact (square hm).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

theorem logarithm (hm : m ≤ (D+2)^k) :
    Nat.log 2 (m^2) ≤ (Scales.mk D).r * (2*k) :=
  (Nat.log_mono_right (binary hm)).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

theorem abelian (hm : m ≤ (D+2)^k) :
    abelianCap m ≤ (Scales.mk D).P ^ abelianPower k := by
  have hr := (Scales.mk D).r_pos
  have hl : Nat.log 2 (m^2)+1 ≤ (Scales.mk D).r * (2*k+1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (logarithm hm) hr
  unfold abelianCap
  refine (Nat.pow_le_pow_left (binary hm) _).trans
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) hl).trans ?_)
  rw [Scales.P,← pow_mul,← pow_mul,Nat.mul_mul_mul_comm,← pow_two]
  exact le_rfl

theorem degree (hd : d ≤ D) : max 1 d ≤ (Scales.mk D).P :=
  max_le ((by decide : 1 ≤ 2).trans (Scales.mk D).two_le_P)
    (hd.trans ((Nat.le_add_right D 2).trans (Scales.mk D).degree_le_P))

theorem width (hd : d ≤ D) (hm : m ≤ (D+2)^k) :
    unitWidth d a m ≤ (Scales.mk D).P ^ unitPower a k := by
  have h₂ := (Scales.mk D).two_le_P
  have hp : (Scales.mk d).P ≤ (Scales.mk D).P := Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 2)) _)
  have hx := degree hd
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (abelian hm)
    (Nat.pow_le_pow_left hp (max 33 a))) (Size.one ((le_max_right _ _).trans hx)))
      (Size.one ((le_max_left _ _).trans hx))

theorem domain (hd : d ≤ D) (hm : m ≤ (D+2)^k) :
    domainCost d a m ≤ (Scales.mk D).P ^ domainPower a k := by
  let C := Scales.mk D
  have hx := hm.trans (Nat.pow_le_pow_left C.degree_le_P _)
  have ht := (Nat.log_le_self 2 _).trans
    ((square hm).trans (Nat.pow_le_pow_left C.degree_le_P _))
  exact max_le (Size.up C.two_le_P (Size.plus C.two_le_P hx (Size.mul hx
    (Size.mul ht (width (a := a) hd hm)))) (le_max_left _ _))
    (Size.up C.two_le_P (Size.mul (Size.one (degree hd)) hx) (le_max_right _ _))

end GI.Vector.Affine.Price
