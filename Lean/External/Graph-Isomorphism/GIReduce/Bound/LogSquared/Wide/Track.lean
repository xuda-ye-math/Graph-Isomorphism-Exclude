module

public import GIReduce.Bound.LogSquared.Wide.TreeCost
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Global
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Trace

@[expose] public section

/-!
# Polynomial permutation sources along a mixed path

The weight of a fresh position uses a power of d+2. The old
height multiplier is unchanged. The top order argument may still
take logarithms of the larger allowance used for packet bits.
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

def weight (d e : ℕ) := (d+2)^e
theorem width_pos (d e : ℕ) : 0 < weight d e := Nat.pow_pos (by omega)

variable (R : Frame j) (e : ℕ)

theorem starting_weight :
    (ordinary R).weight (weight d e) ≤ weight d e * j.measure^3 := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hd : j.degree + 2 ≤ j.measure^2 := by
    apply (Nat.add_le_add j.degree_le_measure h2).trans
    rw [← two_mul,pow_two]
    exact Nat.mul_le_mul_right _ h2
  apply (ordinary_weight R _).trans
  apply (Nat.add_le_add (hd.trans (Nat.le_mul_of_pos_left _ (width_pos d e)))
    (Nat.mul_le_mul_left _ R.taskMass_measure)).trans
  rw [← Nat.mul_add,← two_mul,pow_succ' j.measure 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)

theorem starting_cost :
    (ordinary R).cost (weight d e) ≤ (d+2)^(2*e) * j.measure^7 := by
  have h3 := (by decide : 3 ≤ 16).trans j.min_measure
  have hj : 0 < j.measure := by omega
  have hw := Nat.pow_le_pow_left (starting_weight R e) 2
  rw [Nat.mul_pow,← Nat.pow_mul,show 3*2 = (6:ℕ) by decide] at hw
  have hv : (ordinary R).volume ≤ (weight d e)^2 * j.measure^6 :=
    ((initial_volume R).trans (Nat.pow_le_pow_right hj (by decide : 3 ≤ 6))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (width_pos d e) _))
  have hc : (ordinary R).cover ≤ (weight d e)^2 * j.measure^6 :=
    (j.degree_le_measure.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (width_pos d e) _))
  apply (Nat.add_le_add (Nat.add_le_add hc hv) hw).trans
  rw [Nat.mul_comm 2 e,Nat.pow_mul (d+2) e 2,pow_succ j.measure 6,← Nat.mul_assoc]
  change _ ≤ (weight d e ^ 2 * j.measure ^ 6) * j.measure
  apply le_trans _ (Nat.mul_le_mul_left _ h3)
  omega

theorem initial (main : GI.CFSG) :
    (ordinary R).allowance (weight d e) ≤ (power e).eval (d+2) j.measure := by
  apply (Nat.mul_le_mul (initial_multiplier R main.factors main.outer_estimates)
    (starting_cost R e)).trans
  rw [power,Monomial.eval,Nat.pow_add,mul_left_comm]

abbrev Reaches (R : Frame j) (e : ℕ) (y : State) :=
  Path d (weight d e) (ordinary R) y

end Track
end GI.LogSquared.Wide
end
