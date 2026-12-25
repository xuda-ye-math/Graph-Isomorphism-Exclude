module

public import GIReduce.Bound.LogSquared.Wide.Accounting

@[expose] public section

/-!
# A root envelope for every structural address

The polynomial envelope uses only the degree parameter and the
original input measure. Lift it to the squared-logarithm account
only at the point of estimating local work.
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

def extent (j : Internal d) (e : ℕ) := ((d+2)*j.measure)^sizePower e

theorem min_extent (j : Internal d) (e : ℕ) :
    (d+2)*j.measure ≤ extent j e :=
  Nat.le_self_pow (Nat.mul_ne_zero (Nat.add_pos_left (by decide) _).ne' (by decide)) _

theorem room (j : Internal d) (e : ℕ) : j.measure ≤ extent j e :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)).trans (min_extent j e)

theorem extent_degree (j : Internal d) (e : ℕ) : d ≤ extent j e :=
  (Nat.le_add_right _ 2).trans ((Nat.le_mul_of_pos_right _
    ((by decide : 0 < 16).trans_le j.min_measure)).trans (min_extent j e))

theorem extent_paid (j : Internal d) (e : ℕ) :
    extent j e ≤ LogSquaredBudget (sizePower e) (sizePower e) j.measure d := by
  rw [extent,mul_pow,LogSquaredBudget.scale]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _)
    (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)

variable (main : GI.CFSG) (y : Ticket R e)
include main

theorem extent_cost :
    (Mixed.ordinary y.frame).cost (weight d e) ≤ ((d+2)*j.measure)^exponent e :=
  (full_cost main y.reached).trans (power_bound e d j.measure ((by decide : 2 ≤ 16).trans j.min_measure))

theorem extent_mass : y.frame.taskMass ≤ extent j e := by
  apply (full_mass main y.reached).trans
  have h := (by decide : 2 ≤ 16).trans j.min_measure
  apply (power_bound e d j.measure h).trans
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by unfold sizePower; omega)

theorem extent_size : y.job.measure ≤ extent j e := by
  rcases y.compact with h|h
  · exact h.trans (room _ _)
  apply (y.job.compressed_size h).trans
  rw [extent,sizePower,pow_mul]
  exact Nat.pow_le_pow_left (((Mixed.ordinary y.frame).size_le _).trans
    ((extent_cost main y).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (by omega) ((by decide : 0 < 16).trans_le j.min_measure))
      (Nat.le_add_left _ _)))) _

end Cost
end Track
end GI.LogSquared.Wide
end
