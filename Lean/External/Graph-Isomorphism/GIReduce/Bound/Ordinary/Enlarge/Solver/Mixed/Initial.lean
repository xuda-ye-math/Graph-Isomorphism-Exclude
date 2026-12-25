module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Path

@[expose] public section

/-!
# Initial funding from the actual ordinary input

Only the original cover degree and task mass enter here. In
particular the final exponent does not depend on the number of
returns between the three kinds of task.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

set_option exponentiation.threshold 1024

def factor (d e : ℕ) := (Scales.mk d).P ^ e

theorem factor_pos (d e : ℕ) : 0 < factor d e := pow_pos (Scales.mk d).P_pos _

def power (e : ℕ) : Monomial := ⟨2*e,GI.CFSG.Scale.mixedBits*(2*GI.Bound.HeightScale.rankPower)+7⟩

variable (R : Frame j) (e : ℕ)

theorem initial_weight :
    (ordinary R).weight (factor d e) ≤ factor d e * j.measure^3 := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hd : j.degree + 2 ≤ j.measure^2 := by
    apply (Nat.add_le_add j.degree_le_measure h2).trans
    rw [← two_mul,pow_two]
    exact Nat.mul_le_mul_right _ h2
  apply (ordinary_weight R _).trans
  apply (Nat.add_le_add (hd.trans (Nat.le_mul_of_pos_left _ (factor_pos d e)))
    (Nat.mul_le_mul_left _ R.taskMass_measure)).trans
  rw [← Nat.mul_add,← two_mul,pow_succ' j.measure 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)

theorem initial_volume : (ordinary R).volume ≤ j.measure^3 := by
  rw [pow_succ' j.measure 2]
  exact Nat.mul_le_mul (R.slotWidth_le.trans j.degree_le_measure) R.taskMass_measure

theorem initial_cost :
    (ordinary R).cost (factor d e) ≤ (Scales.mk d).P^(2*e) * j.measure^7 := by
  have h3 := (by decide : 3 ≤ 16).trans j.min_measure
  have hj : 0 < j.measure := by omega
  have hw := Nat.pow_le_pow_left (initial_weight R e) 2
  rw [Nat.mul_pow,← Nat.pow_mul,show 3*2 = (6:ℕ) by decide] at hw
  have hv : (ordinary R).volume ≤ (factor d e)^2 * j.measure^6 :=
    ((initial_volume R).trans (Nat.pow_le_pow_right hj (by decide : 3 ≤ 6))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (factor_pos d e) _))
  have hc : (ordinary R).cover ≤ (factor d e)^2 * j.measure^6 :=
    (j.degree_le_measure.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (factor_pos d e) _))
  apply (Nat.add_le_add (Nat.add_le_add hc hv) hw).trans
  rw [Nat.mul_comm 2 e,Nat.pow_mul (Scales.mk d).P e 2,pow_succ j.measure 6,← Nat.mul_assoc]
  change _ ≤ (factor d e ^ 2 * j.measure ^ 6) * j.measure
  apply le_trans _ (Nat.mul_le_mul_left _ h3)
  omega

variable (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
include models estimates

theorem initial_tokens :
    (ordinary R).tokens ≤ 2*GI.Bound.HeightScale.rankPower*Nat.log 2 j.measure := by
  have h := R.taskLabel_rank models estimates
  change R.taskLabel.rank + (R.taskLabel.rank + 0) ≤ _
  rw [Nat.mul_assoc]
  omega

theorem initial_multiplier :
    (2^GI.CFSG.Scale.mixedBits)^(ordinary R).tokens ≤ j.measure^(GI.CFSG.Scale.mixedBits*(2*GI.Bound.HeightScale.rankPower)) := by
  have hj := (by decide : 0 < 16).trans_le j.min_measure
  apply (Nat.pow_le_pow_right (Nat.pow_pos (by decide) : 0 < 2^GI.CFSG.Scale.mixedBits)
    (initial_tokens R models estimates)).trans
  rw [← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm _ (Nat.log 2 j.measure),Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hj.ne') _

theorem initial_allowance :
    (ordinary R).allowance (factor d e) ≤ (power e).eval (Scales.mk d).P j.measure := by
  apply (Nat.mul_le_mul (initial_multiplier R models estimates) (initial_cost R e)).trans
  rw [power,Monomial.eval,Nat.pow_add,mul_left_comm]

end Mixed

end GI.Faithful.Ordinary.Frame
