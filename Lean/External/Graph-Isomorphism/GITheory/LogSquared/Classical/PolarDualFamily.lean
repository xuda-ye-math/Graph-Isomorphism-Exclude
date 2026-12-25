module

public import GITheory.LogSquared.Classical.PolarOutput

@[expose] public section

/-!
# An invariant spanning dual orbit in the orthogonal series
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal GI.FiniteAlgebra Natural Module Twist.Data Submodule
attribute [local instance] finiteAut

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Finite W] [Finite F]
    {Q : QuadraticForm F W} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {J : Subgroup (MulAut T)}
    (f : omegaGroup Q →* T) (hJ : GI.Simple.inner T ≤ J) (ρ : ProjectiveRight K J M)

theorem dual_family (main : GI.CFSG) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ (toInner f hJ)) (hd : 2 ≤ finrank K M) :
    Nonempty (Family (dualAction ρ) ((finrank K M)^(48+2*GI.CFSG.Scale.outerPower))) := by
  have h := family_bound f hJ (dualAction ρ) main hp hq hm hf hk (dual_irreducible ρ _ hi)
    (by rw [Subspace.dual_finrank_eq]; exact hd)
  rwa [Subspace.dual_finrank_eq] at h

end GI.LogSquared.Classical.Polar
