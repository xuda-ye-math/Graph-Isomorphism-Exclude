module

public import GITheory.Position.Price.Log

@[expose] public section

/-!
# A telescoping integer budget for a regular branching step

At a node with a children of size e, their combined reserve pays the
current charge and the reserve of the parent. Summing over the forest
only charges the leaves. All estimates are on integer powers of two.
-/

namespace GI.Position.Price

def cap (t n : ℕ) := min (24*t) (2*(n*lg n))

def level (t n : ℕ) := 10 * lg n + cap t n

def scale (n : ℕ) := 4 * lg n + 210

def reserve (t n : ℕ) := n * (34*t - level t n) + t * scale n

variable {a e m t c : ℕ}

theorem leaf (t : ℕ) : t + reserve t 1 = 245*t := by
  simp [reserve,level,lg,cap,scale]
  omega

theorem cap_mono (h : e ≤ m) : cap t e ≤ cap t m :=
  min_le_min le_rfl (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h (Nat.log_mono_right h)))

theorem level_le (h : m ≤ 2^t) : level t m ≤ 34*t := by
  have := lg_le h
  unfold level cap
  omega

theorem level_rise (ha : 0 < a) (he : 0 < e) :
    level t e + 10*lg a ≤ level t (a*e) := by
  have hm := cap_mono (t := t) (Nat.le_mul_of_pos_left e ha)
  have hl := lg_mul_lower ha he
  unfold level
  omega

theorem cap_rise (ha : 7 ≤ a) (he : 0 < e) (he' : e < a)
    (hh : altSize (a-1) ≤ 2^t) :
    cap t e + 2*(a*lg a) ≤ cap t (a*e) := by
  have hh' := large_local ha hh
  have hle : e * lg e ≤ a * lg a := Nat.mul_le_mul he'.le (Nat.log_mono_right he'.le)
  unfold cap
  apply le_min
  · omega
  by_cases he1 : e = 1
  · subst e
    simp [lg]
  have hae : a+a ≤ a*e := by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left a (by omega)
  have hm : lg a ≤ lg (a*e) := Nat.log_mono_right (by omega)
  have := Nat.mul_le_mul hae hm
  rw [Nat.add_mul] at this
  omega

theorem level_large (ha : 7 ≤ a) (he : 0 < e) (he' : e < a)
    (hh : altSize (a-1) ≤ 2^t) :
    level t e + 2*(a*lg a) ≤ level t (a*e) := by
  have := cap_rise ha he he' hh
  have hm : lg e ≤ lg (a*e) := Nat.log_mono_right (Nat.le_mul_of_pos_left e (by omega))
  unfold level
  omega

theorem scale_rise (ha : 2 ≤ a) (he : 0 < e) :
    a*(101+lg e) + scale (a*e) ≤ a * scale e := by
  have hl := lg_mul_upper (a := a) (by omega) he
  have h1 := Nat.mul_le_mul_right (lg e) ha
  unfold scale
  nlinarith

theorem pay (ha : 2 ≤ a) (he : 0 < e) (hm : a*e ≤ 2^t)
    (hc : level t e + c ≤ level t (a*e)) :
    t*(a*(101+lg e)) + a*e*c + reserve t (a*e) ≤ a * reserve t e := by
  have ht := level_le hm
  have hd : c + (34*t - level t (a*e)) ≤ 34*t - level t e := by omega
  have h1 := Nat.mul_le_mul_left (a*e) hd
  have h2 := Nat.mul_le_mul_left t (scale_rise ha he)
  unfold reserve
  exact le_trans (le_of_eq (by ring)) ((Nat.add_le_add h1 h2).trans (le_of_eq (by ring)))

end GI.Position.Price
