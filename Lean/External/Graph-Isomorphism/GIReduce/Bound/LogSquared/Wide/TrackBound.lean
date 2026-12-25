module

public import GIReduce.Bound.LogSquared.Wide.Track

@[expose] public section

/-!
# Size and order bounds with one fixed root

The source bound is polynomial in d and the root degree. The order
budget for the top keeps one increment for the terminal comparison.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {e : ℕ} {y : State}

variable {R : Frame j} (main : GI.CFSG) (h : Reaches R e y)
include main h

theorem full_cost : y.cost (weight d e) ≤ (power e).eval (d+2) j.measure :=
  (h.cost (width_pos d e)).trans (initial R e main)

theorem full_degree : y.cover + 2 ≤ (power e).eval (d+2) j.measure :=
  (y.size_le _).trans (full_cost main h)

theorem full_mass : y.mass ≤ (power e).eval (d+2) j.measure :=
  (y.mass_le _ (width_pos d e)).trans ((y.weight_le _).trans (full_cost main h))

theorem full_volume : y.volume ≤ (power e).eval (d+2) j.measure :=
  (y.volume_le _).trans (full_cost main h)

theorem current :
    CurrentTop.Trace (power e) d j.measure R.taskLabel R.topLog y.label y.topLog :=
  h.trace (width_pos d e) ((initial R e main).trans
    ((power e).monotone (Scales.mk d).degree_le_P le_rfl))

theorem order :
    y.topLog + CurrentTop.increment (power e) d j.measure ≤
      R.topLog + CurrentTop.parameter d j.measure ^ Raised.index (power e) := by
  have hx : CurrentTop.credit R.taskLabel ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 j.measure := by
    apply le_trans _ (R.taskLabel_rank main.factors main.outer_estimates)
    exact Nat.add_le_add_left (by split <;> decide) _
  have h₁ := CurrentTop.original_total (p := power e) (d := d) hx
  rw [Nat.succ_mul] at h₁
  have h₂ := CurrentTop.trace_bound (current main h)
  unfold Raised.index
  omega

def exponent (e : ℕ) := (power e).param + 5 * (power e).size

theorem compact (hj : j.Compact) :
    y.cost (weight d e) ≤ (d+2+j.degree)^(exponent e) := by
  apply (full_cost main h).trans
  rw [exponent,pow_add,pow_mul,Monomial.eval]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left ((j.compressed_size hj).trans (Nat.pow_le_pow_left (by omega) _)) _)

omit h in
theorem measure {g : Internal d} {S : Frame g} (z : Reaches R e (ordinary S))
    (hc : g.measure ≤ j.measure ∨ g.Compact) :
    g.measure ≤ (Mixed.packet e).eval (d+2) j.measure := by
  rw [Mixed.packet,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  rcases hc with ht | ht
  · have hp : 0 < (power e).size := by
      change 0 < GI.CFSG.Scale.mixedBits*(2*HeightScale.rankPower)+7
      exact Nat.add_pos_right _ (by decide : 0 < 7)
    refine ht.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.pow_le_pow_left ?_ _))
    exact (Nat.le_self_pow hp.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  exact (g.compressed_size ht).trans (Nat.pow_le_pow_left (full_degree main z) _)

end Track
end GI.LogSquared.Wide
end
