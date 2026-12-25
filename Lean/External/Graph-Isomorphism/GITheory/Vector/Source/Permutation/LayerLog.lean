module

public import GITheory.Vector.Source.Permutation.Layers
public import GITheory.Vector.Source.Permutation.Log

@[expose] public section

/-!
# Costs of residual layers after removing the selected factors

If the selected factors cover all nonabelian factors in D, the
remaining multiset survives in G/D. A permutation action of that
quotient with solvable kernel bounds the sum of the binary logarithms
with multiplicity, as well as the integer and product versions.
-/

namespace GI.Vector.Source.Permutation

universe u

variable {I : Type*} {X G : Type u} [Finite X] [Group G] [Finite G]

theorem log_sum_le_bits (S : Finset I) (r ν : I → ℕ) :
    ∑ i ∈ S, (r i : ℝ) * Real.logb 2 (ν i) ≤
      ((∑ i ∈ S, r i * Nat.clog 2 (ν i) : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.natCeil_logb_natCast,Nat.cast_ofNat]
  exact Nat.le_ceil _

theorem product_sum_le_bits (S : Finset I) (r ν : I → ℕ) :
    ∏ i ∈ S, ν i ^ r i ≤ 2 ^ (∑ i ∈ S, r i * Nat.clog 2 (ν i)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

theorem log_layers (p : G →* Equiv.Perm X) [Group.IsSolvable p.ker]
    (S : Finset I) (r ν : I → ℕ)
    (h : ∑ i ∈ S, r i • ({ν i} : Multiset ℕ) ≤ indices G) :
    ∑ i ∈ S, (r i : ℝ) * Real.logb 2 (ν i) ≤ 256 * ((Nat.card X - 1 : ℕ) : ℝ) :=
  (log_sum_le_bits S r ν).trans (by exact_mod_cast bits_layers p S r ν h)

theorem product_layers (p : G →* Equiv.Perm X) [Group.IsSolvable p.ker]
    (S : Finset I) (r ν : I → ℕ)
    (h : ∑ i ∈ S, r i • ({ν i} : Multiset ℕ) ≤ indices G) :
    ∏ i ∈ S, ν i ^ r i ≤ 2 ^ (256 * (Nat.card X - 1)) :=
  (product_sum_le_bits S r ν).trans (Nat.pow_le_pow_right (by decide) (bits_layers p S r ν h))

variable [DecidableEq I] {S A : Finset I}

theorem submultiset_skipped (D : Subgroup G) [D.Normal] (hS : S ⊆ A) (M : I → Multiset ℕ)
    (hD : indices D ≤ ∑ i ∈ S, M i) (hA : ∑ i ∈ A, M i ≤ indices G) :
    ∑ i ∈ A \ S, M i ≤ indices (G ⧸ D) := by
  apply submultiset_quotient D
  apply le_trans (Multiset.add_le_add_right hD)
  rw [add_comm,Finset.sum_sdiff hS]
  exact hA

theorem skipped (D : Subgroup G) [D.Normal] (p : G ⧸ D →* Equiv.Perm X)
    [Group.IsSolvable p.ker] (hS : S ⊆ A) (r ν : I → ℕ)
    (hD : indices D ≤ ∑ i ∈ S, r i • ({ν i} : Multiset ℕ))
    (hA : ∑ i ∈ A, r i • ({ν i} : Multiset ℕ) ≤ indices G) :
    (∑ i ∈ A \ S, r i * Nat.clog 2 (ν i) ≤ 256 * (Nat.card X - 1)) ∧
    (∏ i ∈ A \ S, ν i ^ r i ≤ 2 ^ (256 * (Nat.card X - 1))) ∧
    ∑ i ∈ A \ S, (r i : ℝ) * Real.logb 2 (ν i) ≤ 256 * ((Nat.card X - 1 : ℕ) : ℝ) := by
  have h := submultiset_skipped D hS _ hD hA
  exact ⟨bits_layers p _ r ν h,product_layers p _ r ν h,log_layers p _ r ν h⟩

end GI.Vector.Source.Permutation
