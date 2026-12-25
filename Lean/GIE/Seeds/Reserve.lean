module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Slack for four exceptional sets in a family of shortest paths -/

namespace GIE.Seeds

variable {h d b t m e : ℕ}

theorem short_scale (hh : 0 < h) (ht : 144*d^2*h ≤ t) : d ≤ t := by
  have hz : d ≤ d^2 := Nat.le_self_pow (by decide) d
  have a := Nat.le_mul_of_pos_right (d^2) hh
  linarith

/-- The same estimate controls the pair projection and both arm projections. -/
theorem reserves (hh : 0 < h) (hb : 0 < b) (hd : h^2 ≤ d)
    (ht : 144*d^2*h ≤ t) (edges : e ≤ d*(b*h)) (capacity : b*t ≤ d*(b*h+m)) :
    8*(e*(h*h)) < b*t ∧ 8*(2*e) < b*t ∧ 8*e < m := by
  have p := lt_of_lt_of_le (Nat.pow_pos hh) hd
  have q := Nat.mul_pos p (Nat.mul_pos p (Nat.mul_pos hb hh))
  have a := Nat.mul_le_mul_left b ht
  have l := Nat.le_mul_of_pos_left (d*(b*h)) p
  have r := Nat.mul_le_mul_left d edges
  have y := Nat.mul_le_mul_left e hd
  exact ⟨by linarith,by linarith,Nat.lt_of_mul_lt_mul_left (by linarith : d*(8*e) < d*m)⟩

end GIE.Seeds
