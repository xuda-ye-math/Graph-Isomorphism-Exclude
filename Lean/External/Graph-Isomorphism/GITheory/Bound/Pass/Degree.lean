module

public import GITheory.Bound.Pass.Record

@[expose] public section

/-!
# I2. Polynomial task domains

The width of a newly numbered part is allowed a separate parameter power.
The accumulated factor between resets has no such power. Only the number
of C and R nodes, bounded by the initial rank, enters that exponent.
-/

namespace GI.Tasks

open GI.Bound

namespace Record

variable {X E K W : ℕ} {x y : Record} {t : TaskTree}

theorem depth_power {n : ℕ} (hX : 1 ≤ X) (h : n ≤ K * Nat.log 2 X) :
    ((2 : ℝ) ^ 18) ^ n ≤ (X : ℝ) ^ (18 * K) := by
  have hl : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  calc
    _ ≤ ((2 : ℝ) ^ 18) ^ (K * Nat.log 2 X) := pow_le_pow_right₀ (by norm_num) h
    _ = ((2 : ℝ) ^ Nat.log 2 X) ^ (18 * K) := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ (Nat.log 2 X)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _

theorem domain_bound (hX : 1 ≤ X) (h : Reaches t W x y)
    (hM : ∀ m, t.HasMass m → m ≤ (X : ℝ) ^ E)
    (hr : t.label.rank + 1 ≤ K * Nat.log 2 X) :
    y.parts.sum ≤ W * X ^ (18 * K + E) := by
  have hn : x.label.rank - y.label.rank ≤ K * Nat.log 2 X := by
    rw [root_label h]
    omega
  have he : (y.parts.sum : ℝ) ≤ (W : ℝ) * (X : ℝ) ^ (18 * K + E) := by
    calc
      _ ≤ y.volume := y.degree_le
      _ ≤ _ := (growth h hM).2
      _ ≤ (X : ℝ) ^ (18 * K) * ((W : ℝ) * X ^ E) :=
        mul_le_mul_of_nonneg_right (depth_power hX hn) (by positivity)
      _ = _ := by rw [pow_add, mul_left_comm]
  exact_mod_cast he

end Record

/-- The two estimates on the initial ordinary task required by the count. -/
structure Initial (t : TaskTree) (N : ℕ) : Prop where
  valid : t.Valid
  size : 16 ≤ N
  mass : t.mass ≤ (N : ℝ) ^ 2
  potential : t.label.potential ≤ 2 ^ 46 * ((Nat.log 2 N : ℝ) + 1)

namespace Initial

variable {t : TaskTree} {N : ℕ} (h : Initial t N)

include h

theorem mass_bound : ∀ m, t.HasMass m → m ≤ (N : ℝ) ^ (2 ^ 70) :=
  (TaskTree.count h.valid h.size h.mass h.potential).2.2

theorem nodes : t.nodes ≤ N ^ (2 ^ 70) :=
  (TaskTree.count h.valid h.size h.mass h.potential).1

theorem rank : t.label.rank + 1 ≤ 2 ^ 63 * Nat.log 2 N :=
  Label.initial_rank h.size h.potential

theorem local_degree {x y : Record} {W : ℕ} (hr : Record.Reaches t W x y) :
    y.parts.sum ≤ W * N ^ (18 * 2 ^ 63 + 2 ^ 70) :=
  Record.domain_bound (le_trans (by decide) h.size) hr h.mass_bound h.rank

end Initial

namespace Record

def degreePrice (p : Monomial) := p.product ⟨0, 18 * 2 ^ 63 + 2 ^ 70⟩

theorem polynomial {t : TaskTree} {N W : ℕ} {x y : Record} {p : Monomial} {sc : Scales}
    (h : Initial t N) (hr : Reaches t W x y) (hw : W ≤ p.eval sc.P N) :
    y.parts.sum ≤ (degreePrice p).eval sc.P N := by
  rw [degreePrice, Monomial.product_eval]
  change _ ≤ p.eval sc.P N * (sc.P ^ 0 * N ^ (18 * 2 ^ 63 + 2 ^ 70))
  rw [Nat.pow_zero, Nat.one_mul]
  exact le_trans (h.local_degree hr) (Nat.mul_le_mul_right _ hw)

end Record

end GI.Tasks
