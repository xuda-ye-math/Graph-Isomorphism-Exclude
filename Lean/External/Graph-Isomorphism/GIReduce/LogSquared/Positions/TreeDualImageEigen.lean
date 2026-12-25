module

public import GIReduce.LogSquared.Positions.TreeDualImageSplits
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-!
# A split scalar-power relation gives an eigenvalue without semisimplicity
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}

/-- A scalar in front of the operator allows later steps to renormalize
their chosen projective lifts without changing the splitting field. -/
def splitRelation (n : ℕ) (u : End F V) : Prop :=
  ∃ (z : Fˣ) (c : F), ((z : F) • u)^n = c • (1 : End F V) ∧
    Polynomial.Splits ((X : F[X])^n - C c)

structure SplitAction (n : ℕ) : Prop where
  positive : 0 < n
  exact_lifts : ∀ g, ∀ k ∈ f.ker, Discrepancy.Exact A g k
  splits : ∀ k ∈ f.ker, splitRelation n (A.act k).toLinearMap

theorem eigen_of_power [Nontrivial V] [Module.Finite F V] (hn : 0 < n)
    {u : End F V} {c : F} (hu : u^n = c • (1 : End F V))
    (hs : Polynomial.Splits ((X : F[X])^n - C c)) :
    ∃ μ, u.HasEigenvalue μ := by
  have hne : (X : F[X])^n - C c ≠ 0 := by
    intro he
    have h := natDegree_X_pow_sub_C (n := n) c
    rw [he,natDegree_zero] at h
    omega
  have hd : minpoly F u ∣ X^n - C c := by
    apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,hu,sub_self]
  have hp := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) u)
  obtain ⟨μ,hμ⟩ := (hs.of_dvd hne hd).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne hp.ne')
  exact ⟨μ,Module.End.hasEigenvalue_of_isRoot hμ⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

