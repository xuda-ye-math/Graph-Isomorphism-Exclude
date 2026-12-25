module

public import GIReduce.Bound.Height.Initial.Mass
public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.Group.Height.Section.Closure
public import GITheory.Bound.Cost.Comparison

@[expose] public section

/-!
# The initial potential on an ordinary frame

The logarithmic contribution is bounded by the logarithm of the square of
the original degree. The larger size argument is needed only to absorb the
absolute coefficient of the permutation section theorem.
-/

namespace GI

set_option exponentiation.threshold 1024

namespace Bound.HeightScale

theorem allowance {N : ℕ} (hN : 16 ≤ N) :
    (2 ^ 564 * CFSG.Scale.cube + 2) * (Nat.log 2 N + 1) ≤ 2 ^ 46 * (Nat.log 2 (expand N) + 1) := by
  have h : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  calc
    _ ≤ (2 ^ 564 * CFSG.Scale.cube + 2) * (2 * Nat.log 2 N) := Nat.mul_le_mul_left _ (by omega)
    _ = ((2 ^ 564 * CFSG.Scale.cube + 2) * 2) * Nat.log 2 N := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 ^ 46 * power) * Nat.log 2 N := Nat.mul_le_mul_right _ (by
      rw [power_eq]
      have := CFSG.Scale.cube_pos
      omega)
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((log_lower (N := N) (by omega)).trans (Nat.le_succ _))

end Bound.HeightScale

namespace Faithful.Ordinary.Frame

open GI.Height GI.Bound

variable {d N : ℕ} {j : Internal d} (F : Frame j)

theorem part_mass_log (hn : j.degree ≤ N) (i : Fin F.m) (hi : Nontrivial (F.Part i)) :
    Real.logb 2 (mass (F.Part i)) ≤ ((2 * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < mass (F.Part i) := by exact_mod_cast mass.pos (F.Part i)
  have hm : (mass (F.Part i) : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast (F.part_mass i).trans (F.taskMass_degree.trans (Nat.pow_le_pow_left hn 2))
  refine (Real.logb_le_logb_of_le (by norm_num) hp hm).trans ?_
  rw [Real.logb_pow,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_comm 1] using (binary_log_bounds N).2.le)
    (Nat.cast_nonneg _)

variable (main : CFSG.Factors) (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
include main estimates

theorem part_height (hn : j.degree ≤ N) (i : Fin F.m) :
    height (F.Part i) ≤ 2 ^ 564 * CFSG.Scale.cube * (Nat.log 2 N + 1) := by
  have hh := height.perm_section_of_estimates main estimates (F.part_perm_section i)
  rw [Nat.card_fin] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hn) _))

theorem taskPotential_bound (hn : j.degree ≤ N) :
    F.taskPotential ≤ (((2 ^ 564 * CFSG.Scale.cube + 2) * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
  apply F.potential_le (Nat.cast_nonneg _)
  intro i hi
  rw [Nat.add_mul,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (F.part_height main estimates hn i)) (F.part_mass_log hn i hi)

theorem taskPotential_scaled (hN : 16 ≤ N) (hn : j.degree ≤ N) :
    F.taskPotential ≤ 2 ^ 46 * ((Nat.log 2 (HeightScale.expand N) : ℝ) + 1) := by
  refine (F.taskPotential_bound main estimates hn).trans ?_
  exact_mod_cast HeightScale.allowance hN

end Faithful.Ordinary.Frame

end GI
