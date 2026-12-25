module

public import GIReduce.Bound.LogSquared.Focused.Space

@[expose] public section

/-!
# Two different scales for the same walk

The number of requests counts only the sizes of the explicit
representations and the table trace. The larger local fee can
enter the work estimate without entering the request bound.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Early
open Track

open Track.Child
variable {e p b m : ℕ}

open GI.Tables
variable {W fee work calls : ℕ}

theorem effort (hn : 2 ≤ N) (hw : W ≤ N) (hf : fee ≤ N) (ht : work ≤ N) :
    fee + Route.effort W W fee work ≤ N^13 := by
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans hn)
  have h₂ := Nat.pow_le_pow_left hw 2
  have h₃ := Size.plus hn h₂ h₁
  have h₄ := Size.plus hn (Size.one hf) (Size.one ht)
  have h₅ : Route.stepWork W fee work ≤ N^6 :=
    Size.plus hn (Size.one hf) (Size.mul h₃ h₄)
  have h₆ := Size.plus hn (Size.one hf) (Size.mul (Size.plus hn (Size.one hw) h₁) h₅)
  exact Size.plus hn (Size.one hf)
    (Size.plus hn (Size.mul h₂ h₆) (Size.plus hn (Size.one hf) h₄))

theorem count (hn : 2 ≤ N) (hw : W ≤ N) (hc : calls ≤ N) :
    Route.count W W calls ≤ N^8 := by
  have h := Size.one ((by decide : 1 ≤ 2).trans hn)
  exact Size.mul (Size.plus hn (Size.mul (Nat.pow_le_pow_left hw 3)
    (Size.plus hn (Nat.pow_le_pow_left hw 2) h)) h) (Size.one hc)

def exponent (e b : ℕ) := max 1 (max (initial e) b)

theorem cover (j : Internal d) (e b : ℕ) :
    2 ≤ Cost.limit j (exponent e b) ∧ degree j e ≤ Cost.limit j (exponent e b) ∧
    Cost.limit j b ≤ Cost.limit j (exponent e b) := by
  have hh := (by decide : 2 ≤ 16).trans (j.min_measure.trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
  have h : 0 < (d+2)*j.measure := by omega
  exact ⟨(Size.one hh).trans (Nat.pow_le_pow_right h (le_max_left _ _)),
    (degree_bound j e).trans (Nat.pow_le_pow_right h
      ((le_max_left _ _).trans (le_max_right _ _))),
    Nat.pow_le_pow_right h ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem below (j : Internal d) (b : ℕ) : Cost.limit j b ≤ Cost.workFee j b := by
  rw [Cost.limit,mul_pow,Cost.workFee,LogSquaredBudget.scale]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _)
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

theorem work_price (hf : fee ≤ Cost.workFee j b) (ht : work ≤ Cost.workFee j b) :
    fee + Route.effort (degree j e) (degree j e) fee work ≤
      Cost.workFee j (exponent e b * 13) := by
  obtain ⟨h₁,h₂,_⟩ := cover j e b
  have h : b ≤ exponent e b := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ := below j (exponent e b)
  exact (effort (h₁.trans h₃) (h₂.trans h₃)
    (hf.trans (Cost.embed h h)) (ht.trans (Cost.embed h h))).trans (LogSquaredBudget.power le_rfl 13)

theorem call_price (hc : calls ≤ Cost.limit j m) :
    Route.count (degree j e) (degree j e) calls ≤ Cost.limit j (exponent e m * 8) := by
  obtain ⟨h₁,h₂,h₃⟩ := cover j e m
  rw [Cost.limit,pow_mul]
  exact count h₁ h₂ (hc.trans h₃)

end Early
end GI.LogSquared.Wide.Focused
end
