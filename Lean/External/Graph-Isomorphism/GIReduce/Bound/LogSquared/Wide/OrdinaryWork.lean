module

public import GIReduce.Bound.LogSquared.Wide.Envelope

@[expose] public section

/-!
# Local work at the squared-logarithm scale

Only the local charges are raised to a fixed power. The recursive
contributions remain additive, with coefficients equal to one.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}
open GI.Tables
namespace Cost
variable {N n t q fee work extra : ℕ}

open Child

def rate (e a b : ℕ) := sizePower e + b + (a + (sizePower e + 1 + 1) * Stair.price a)

theorem embed {r s t : ℕ} (hr : r ≤ t) (hs : s ≤ t) :
    LogSquaredBudget r s n d ≤ LogSquaredBudget t t n d := by
  rw [LogSquaredBudget.scale,LogSquaredBudget.scale]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hr)
    (Nat.pow_le_pow_right (by omega) hs)

theorem extra_bound (j : Internal d) (e a b : ℕ) :
    returnCost j e a ≤ LogSquaredBudget (rate e a b) (rate e a b) j.measure d := by
  have h := LogSquaredBudget.sum (extent_paid j e)
    (show 2 ≤ LogSquaredBudget 0 1 j.measure d by simp [LogSquaredBudget])
  rw [Nat.add_zero] at h
  have ha : scale d ^ a ≤ LogSquaredBudget a 0 j.measure d := by
    rw [LogSquaredBudget.scale,pow_zero,mul_one]
  rw [returnCost,LogSquaredBudget.scale]
  apply (LogSquaredBudget.product ha (LogSquaredBudget.power h (Stair.price a))).trans
  rw [Nat.zero_add]
  apply embed
  · apply Nat.le_add_left_of_le
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2)) _
  exact (Nat.le_add_left _ a).trans (Nat.le_add_left _ (sizePower e+b))

def coefficient (e a b : ℕ) := rate e a b * (15*640+2)

set_option exponentiation.threshold 10000 in
theorem work_bound (main : GI.CFSG) (y : Ticket R e)
    (hf : fee ≤ LogSquaredBudget b b j.measure d)
    (hw : work ≤ LogSquaredBudget b b j.measure d) :
    Pieces.setupCost y.job fee + (7+6*y.frame.taskMass)*widthWork fee work (returnCost j e a) ≤
      LogSquaredBudget (coefficient e a b) (coefficient e a b) j.measure d := by
  have hi : sizePower e ≤ rate e a b := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hb : b ≤ rate e a b := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hz := (extent_paid j e).trans (embed hi hi)
  exact (ordinary (j.min_measure.trans ((room j e).trans hz)) ((extent_degree j e).trans hz)
    ((extent_size main y).trans hz) (hf.trans (embed hb hb)) (hw.trans (embed hb hb))
    (extra_bound j e a b) ((extent_mass main y).trans hz)).trans
      (LogSquaredBudget.power le_rfl _)

end Cost
end Track
end GI.LogSquared.Wide
end
