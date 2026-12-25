module

public import GITheory.Vector.Source.Permutation.Indices
public import GITheory.Vector.Source.Transitive.Minimum
public import GITheory.Group.Height.Permutation

@[expose] public section

/-!
# Minimum degrees of composition factors on a permutation domain

Each rounded-up binary logarithm of a nonabelian factor's minimum
index fits inside its contribution to the existing permutation mass
bound. The alternating cap uses the action on letters. All other
factors use the proper centralizer estimate.
-/

namespace GI.Vector.Source.Permutation

open GI.Simple GI.Height

universe u

theorem simple_bits {T : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) : Nat.clog 2 (minIndex T) ≤ mass T := by
  rw [mass.simple]
  rcases basic_cases T with h | ⟨n,hn,⟨e⟩,h⟩
  · rw [h]
    exact clog_minIndex_le_log_card hn
  have he : EmbedsSym n T :=
    ⟨(alternatingGroup (Fin n)).subtype.comp e.toMonoidHom,
      (alternatingGroup (Fin n)).subtype_injective.comp e.injective⟩
  have hi := minIndex_le_of_embedsSym he
  rw [h]
  apply Nat.clog_le_of_le_pow
  exact hi.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold altCost; omega)))

theorem bits_le_mass (G : Type*) [Group G] [Finite G] :
    ((indices G).map (Nat.clog 2)).sum ≤ mass G := by
  obtain ⟨d⟩ := CompositionChain.exists_for G
  revert ‹Finite G›
  induction d with
  | trivial G =>
    intro _
    rw [indices.trivial,Multiset.map_zero,Multiset.sum_zero]
    exact Nat.zero_le _
  | @step G _ N _ _ _ ih =>
    intro _
    rw [indices.quotient N,Multiset.map_add,Multiset.sum_add,mass.quotient N]
    apply Nat.add_le_add ih
    by_cases h : IsMulCommutative (G ⧸ N)
    · rw [indices.abelian_simple h,Multiset.map_zero,Multiset.sum_zero]
      exact Nat.zero_le _
    rw [indices.simple h,Multiset.map_singleton,Multiset.sum_singleton]
    exact simple_bits h

theorem product_le_bits (D : Multiset ℕ) : D.prod ≤ 2 ^ (D.map (Nat.clog 2)).sum := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons n D ih =>
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) n) ih

theorem product_le_mass (G : Type*) [Group G] [Finite G] :
    (indices G).prod ≤ 2 ^ mass G :=
  (product_le_bits _).trans (Nat.pow_le_pow_right (by decide) (bits_le_mass G))

variable {X : Type u} [Finite X] (H : Subgroup (Equiv.Perm X))

theorem bits_le : ((indices H).map (Nat.clog 2)).sum ≤ 256 * (Nat.card X - 1) :=
  (bits_le_mass H).trans (mass.permutation H)

theorem product_le : (indices H).prod ≤ 2 ^ (256 * (Nat.card X - 1)) :=
  (product_le_bits _).trans (Nat.pow_le_pow_right (by decide) (bits_le H))

theorem bits_solvable_kernel {G : Type u} [Group G] [Finite G] (p : G →* Equiv.Perm X)
    [Group.IsSolvable p.ker] :
    ((indices G).map (Nat.clog 2)).sum ≤ 256 * (Nat.card X - 1) := by
  rw [indices.through_solvable p]
  exact bits_le p.range

theorem product_solvable_kernel {G : Type u} [Group G] [Finite G] (p : G →* Equiv.Perm X)
    [Group.IsSolvable p.ker] :
    (indices G).prod ≤ 2 ^ (256 * (Nat.card X - 1)) := by
  rw [indices.through_solvable p]
  exact product_le p.range

end GI.Vector.Source.Permutation
