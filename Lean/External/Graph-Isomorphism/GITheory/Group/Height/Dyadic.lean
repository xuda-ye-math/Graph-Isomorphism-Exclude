module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integer piecewise-linear logarithms

Interpolate adjacent values of log₂ linearly and round down after
multiplying by C. Evaluation uses binary length and a right shift.
No powering by the price coefficient is needed.
-/

namespace GI.Height.Dyadic

def unit (n : ℕ) := 2 ^ Nat.log 2 n

def score (C n : ℕ) := (Nat.log 2 n - 1) * C + C*n / unit n

def budget (C n : ℕ) := score C n - C/2

variable {a b C r : ℕ}

theorem unit_pos (n : ℕ) : 0 < unit n := Nat.pow_pos (by decide)

theorem unit_le (h : 0 < a) : unit a ≤ a := Nat.pow_log_le_self _ h.ne'

theorem lt_unit (n : ℕ) : n < 2 * unit n := by
  simpa only [unit,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem log_pos (h : 2 ≤ a) : 1 ≤ Nat.log 2 a :=
  Nat.le_log_of_pow_le (by decide) h

theorem floor_add {x d z y : ℕ} (hd : 0 < d) (h : x*d ≤ z*d + y) :
    x ≤ z + y/d := by
  rwa [← Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le hd,Nat.sub_mul,Nat.sub_le_iff_le_add']

theorem lower (C : ℕ) (h : 2 ≤ a) : Nat.log 2 a * C ≤ score C a := by
  have he : C ≤ C*a / unit a := (Nat.le_div_iff_mul_le (unit_pos _)).mpr
    (Nat.mul_le_mul_left _ (unit_le (by omega)))
  have hp := Nat.mul_le_mul_right C (log_pos h)
  rw [one_mul] at hp
  rw [score,Nat.sub_mul,one_mul]
  omega

theorem upper (h : 2 ≤ a) (hC : 0 < C) : score C a < (Nat.log 2 a + 1) * C := by
  have he : C*a / unit a < 2*C := by
    rw [Nat.div_lt_iff_lt_mul (unit_pos _),mul_comm 2 C,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (lt_unit a) hC
  have hp := Nat.mul_le_mul_right C (log_pos h)
  rw [one_mul] at hp
  rw [score,Nat.sub_mul,one_mul,Nat.succ_mul]
  omega

theorem scale_le (C : ℕ) (h : 2 ≤ a) : C ≤ score C a :=
  (Nat.le_mul_of_pos_left _ (log_pos h)).trans (lower C h)

theorem budget_eq (C : ℕ) (h : 2 ≤ a) : budget C a + C/2 = score C a :=
  Nat.sub_add_cancel ((Nat.div_le_self _ _).trans (scale_le C h))

theorem score_step (ha : 2 ≤ a) (hab : a ≤ b) (hC : 0 < C)
    (hr : r*b + C*a ≤ C*b) : score C a + r ≤ score C b := by
  have hb := ha.trans hab
  have hle : r ≤ C := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hr) (by omega)
  have hlog := Nat.log_mono_right (b := 2) hab
  have hl := log_pos ha
  have hw := Nat.div_mul_le_self (C*a) (unit a)
  have hv := Nat.mul_le_mul_left r (unit_le (by omega : 0 < b))
  by_cases he : Nat.log 2 b = Nat.log 2 a
  · have hu : unit b = unit a := by rw [unit,unit,he]
    rw [score,score,he,add_assoc]
    apply Nat.add_le_add_left
    rw [Nat.le_div_iff_mul_le (unit_pos _),Nat.add_mul,hu]
    rw [hu] at hv
    omega
  by_cases he' : Nat.log 2 b = Nat.log 2 a + 1
  · have hu : unit b = 2 * unit a := by rw [unit,unit,he',pow_succ']
    have hm := Nat.mul_le_mul_left C (lt_unit a).le
    rw [← hu] at hm
    have hd : C*a / unit a + r ≤ C + C*b / unit b := by
      apply floor_add (unit_pos _)
      rw [Nat.add_mul,hu,mul_left_comm _ 2]
      rw [hu] at hm hv
      omega
    have hv' : (Nat.log 2 b-1)*C = (Nat.log 2 a-1)*C+C := by
      rw [← Nat.succ_mul,show Nat.log 2 b-1 = Nat.log 2 a - 1 + 1 by omega]
    rw [score,score,hv']
    omega
  have hm := Nat.mul_le_mul_right C (show Nat.log 2 a + 1 + 1 ≤ Nat.log 2 b by omega)
  rw [Nat.succ_mul] at hm
  exact (Nat.add_le_add (upper ha hC).le hle).trans (hm.trans (lower C hb))

theorem step (ha : 2 ≤ a) (hab : a ≤ b) (hC : 0 < C)
    (hr : r*b + C*a ≤ C*b) : budget C a + r ≤ budget C b := by
  have hs := score_step ha hab hC hr
  have h₁ := budget_eq C ha
  have h₂ := budget_eq C (ha.trans hab)
  omega

theorem mono (ha : 2 ≤ a) (hab : a ≤ b) (hC : 0 < C) : budget C a ≤ budget C b :=
  step (r := 0) ha hab hC (by simp [Nat.mul_le_mul_left _ hab])

end GI.Height.Dyadic
