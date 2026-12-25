module

public import GITheory.Group.Height.Dyadic

@[expose] public section

/-!
# The dyadic price pays for both parts of a product dimension

The fractional parts of two mantissas need one of two estimates,
according to whether their product needs another binary digit.
-/

namespace GI.Height.Dyadic

variable {a b C : ℕ}

theorem product_log (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Nat.log 2 (a*b) = Nat.log 2 a + Nat.log 2 b ∨
    Nat.log 2 (a*b) = Nat.log 2 a + Nat.log 2 b + 1 := by
  have h₁ := Nat.mul_le_mul (unit_le (by omega : 0 < a)) (unit_le (by omega : 0 < b))
  rw [unit,unit,← pow_add] at h₁
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) h₁
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt (lt_unit a) (lt_unit b)
  rw [mul_mul_mul_comm,unit,unit,← pow_add,show 2*2 = 2^2 by decide,← pow_add] at h₂
  have hu := Nat.log_lt_of_lt_pow (by positivity) h₂
  omega

theorem first_digit (ha : 0 < a) (hb : 0 < b) (C : ℕ) :
    C*a / unit a + C*b / unit b ≤ C + C*(a*b) / (unit a * unit b) := by
  apply floor_add (Nat.mul_pos (unit_pos _) (unit_pos _))
  have h₁ := Nat.mul_le_mul_right (unit b) (Nat.div_mul_le_self (C*a) (unit a))
  have h₂ := Nat.mul_le_mul_right (unit a) (Nat.div_mul_le_self (C*b) (unit b))
  have h₃ := Nat.mul_le_mul_left C (show a * unit b + b * unit a ≤ unit a * unit b + a * b by
    nlinarith [unit_le ha,unit_le hb])
  nlinarith

theorem second_digit (a b C : ℕ) :
    C*a / unit a + C*b / unit b ≤ 2*C + C*(a*b) / (2 * (unit a * unit b)) := by
  apply floor_add (Nat.mul_pos (by decide) (Nat.mul_pos (unit_pos _) (unit_pos _)))
  have h₁ := Nat.mul_le_mul_right (2 * unit b) (Nat.div_mul_le_self (C*a) (unit a))
  have h₂ := Nat.mul_le_mul_right (2 * unit a) (Nat.div_mul_le_self (C*b) (unit b))
  have h₃ := Nat.mul_le_mul_left C (show 2*a*unit b + 2*b*unit a ≤
      4*unit a*unit b + a*b by nlinarith [lt_unit a,lt_unit b])
  nlinarith

theorem score_mul (C : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    score C a + score C b ≤ score C (a*b) := by
  have h₁ := Nat.mul_le_mul_right C (log_pos ha)
  have h₂ := Nat.mul_le_mul_right C (log_pos hb)
  rw [one_mul] at h₁ h₂
  rcases product_log ha hb with he|he
  · have hu : unit (a*b) = unit a * unit b := by rw [unit,unit,unit,he,pow_add]
    have hd := first_digit (by omega : 0 < a) (by omega : 0 < b) C
    simp only [score,he,hu,Nat.sub_mul,one_mul,add_mul]
    omega
  have hu : unit (a*b) = 2 * (unit a * unit b) := by rw [unit,unit,unit,he,pow_succ',pow_add]
  have hd := second_digit a b C
  simp only [score,he,hu,Nat.sub_mul,one_mul,add_mul]
  omega

theorem budget_mul (C : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    budget C a + budget C b + C/2 ≤ budget C (a*b) := by
  have hs := score_mul C ha hb
  have h₁ := budget_eq C ha
  have h₂ := budget_eq C hb
  have h₃ := budget_eq C (ha.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < b)))
  omega

end GI.Height.Dyadic
