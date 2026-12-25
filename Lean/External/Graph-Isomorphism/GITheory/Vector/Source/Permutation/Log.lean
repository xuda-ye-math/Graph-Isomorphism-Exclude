module

public import GITheory.Vector.Source.Permutation.Bound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Logarithmic weight of nonabelian factors of a permutation group

The subtraction in the degree bound takes place in the natural
numbers, so the empty and singleton domains both have bound zero.
-/

namespace GI.Vector.Source.Permutation

universe u

theorem log_le_bits (D : Multiset ℕ) :
    (D.map (fun n : ℕ => Real.logb 2 n)).sum ≤ ((D.map (Nat.clog 2)).sum : ℝ) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons n D ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Nat.cast_add]
    apply add_le_add _ ih
    rw [← Real.natCeil_logb_natCast,Nat.cast_ofNat]
    exact Nat.le_ceil _

theorem log_le_mass (G : Type*) [Group G] [Finite G] :
    ((indices G).map (fun n : ℕ => Real.logb 2 n)).sum ≤ GI.Height.mass G :=
  (log_le_bits _).trans (Nat.cast_le.mpr (bits_le_mass G))

variable {X : Type u} [Finite X] (H : Subgroup (Equiv.Perm X))

theorem log_le :
    ((indices H).map (fun n : ℕ => Real.logb 2 n)).sum ≤ 256 * ((Nat.card X - 1 : ℕ) : ℝ) :=
  (log_le_bits _).trans (by exact_mod_cast bits_le H)

/-- Every composition series has the same linear bound, with multiplicities. -/
theorem permutation (d : CompositionChain H) :
    (d.minIndices.map (fun n : ℕ => Real.logb 2 n)).sum ≤ 256 * ((Nat.card X - 1 : ℕ) : ℝ) := by
  rw [indices.chain]
  exact log_le H

theorem log_solvable_kernel {G : Type u} [Group G] [Finite G] (p : G →* Equiv.Perm X)
    [Group.IsSolvable p.ker] :
    ((indices G).map (fun n : ℕ => Real.logb 2 n)).sum ≤ 256 * ((Nat.card X - 1 : ℕ) : ℝ) := by
  rw [indices.through_solvable p]
  exact log_le p.range

end GI.Vector.Source.Permutation
