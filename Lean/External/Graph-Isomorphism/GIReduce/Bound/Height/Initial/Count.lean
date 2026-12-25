module

public import GIReduce.Bound.Height.Initial.Root

@[expose] public section

/-!
# Polynomial bounds in the original input size

The count and degree exponents carry a common fixed catalog factor.
The polynomial exponent is independent of the degree parameter.
-/

namespace GI.Tasks

open GI.Bound

set_option exponentiation.threshold 1024

theorem Label.original_rank {x : Label} {N : ℕ} (hn : 2 ≤ N)
    (hr : x.rank + 1 ≤ 2 ^ 63 * Nat.log 2 (HeightScale.expand N)) :
    x.rank + 1 ≤ HeightScale.rankPower * Nat.log 2 N := by
  have hlog : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  calc
    _ ≤ 2 ^ 63 * Nat.log 2 (HeightScale.expand N) := hr
    _ ≤ 2 ^ 63 * (HeightScale.power * (Nat.log 2 N + 1)) :=
      Nat.mul_le_mul_left _ (HeightScale.log_upper N)
    _ ≤ 2 ^ 63 * (HeightScale.power * (2 * Nat.log 2 N)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc,
        show 2 ^ 63 * HeightScale.power * 2 = HeightScale.rankPower by
          rw [HeightScale.power_eq, HeightScale.rankPower]
          omega]

namespace Initial

variable {t : TaskTree} {N : ℕ}

private theorem count_power : HeightScale.power * 2 ^ 70 = HeightScale.countPower :=
  by rw [HeightScale.power_eq, HeightScale.countPower]; omega

private theorem degree_power : HeightScale.power * (18 * 2 ^ 63 + 2 ^ 70) ≤ HeightScale.degreePower := by
  rw [HeightScale.power_eq, HeightScale.degreePower]
  omega

variable (h : Initial t (HeightScale.expand N))
include h

theorem original_min : 2 ≤ N := by
  by_contra! hn
  have he (k : ℕ) : N ^ k ≤ 1 :=
    (Nat.pow_le_pow_left (show N ≤ 1 by omega) k).trans (one_pow k).le
  exact (by decide : ¬16 ≤ 1) (h.size.trans (he HeightScale.power))

theorem original_count :
    t.nodes ≤ N ^ (HeightScale.countPower) ∧ t.charge ≤ (N : ℝ) ^ (HeightScale.countPower) ∧
      ∀ m, t.HasMass m → m ≤ (N : ℝ) ^ (HeightScale.countPower) := by
  have hc := TaskTree.count h.valid h.size h.mass h.potential
  simpa only [HeightScale.expand,Nat.cast_pow,← pow_mul,count_power] using hc

theorem original_nodes : t.nodes ≤ N ^ (HeightScale.countPower) := h.original_count.1

theorem original_charge : t.charge ≤ (N : ℝ) ^ (HeightScale.countPower) := h.original_count.2.1

theorem original_mass : ∀ m, t.HasMass m → m ≤ (N : ℝ) ^ (HeightScale.countPower) := h.original_count.2.2

theorem original_rank : t.label.rank + 1 ≤ HeightScale.rankPower * Nat.log 2 N :=
  Label.original_rank h.original_min h.rank

theorem original_local_degree {x y : Record} {W : ℕ} (hr : Record.Reaches t W x y) :
    y.parts.sum ≤ W * N ^ (HeightScale.degreePower) := by
  have hd := h.local_degree hr
  rw [HeightScale.expand,← Nat.pow_mul] at hd
  exact hd.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) h.original_min) degree_power))

end Initial

namespace Record

noncomputable def originalDegreePrice (p : Monomial) := p.product ⟨0,HeightScale.degreePower⟩

theorem original_polynomial {t : TaskTree} {N T W : ℕ} {x y : Record} {p : Monomial}
    (h : Initial t (HeightScale.expand N)) (hr : Reaches t W x y) (hw : W ≤ p.eval T N) :
    y.parts.sum ≤ (originalDegreePrice p).eval T N := by
  rw [originalDegreePrice,Monomial.product_eval]
  change _ ≤ p.eval T N * (T ^ 0 * N ^ (HeightScale.degreePower))
  rw [Nat.pow_zero,Nat.one_mul]
  exact (h.original_local_degree hr).trans (Nat.mul_le_mul_right _ hw)

end Record

end GI.Tasks
