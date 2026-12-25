module

public import GITheory.LogSquared.Classical.PolarList

@[expose] public section

/-!
# A spanning list of dual lines from the orthogonal scan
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


variable [DecidableEq F] [DecidableEq (Dual K M)]
    (l : Dual (ZMod p) F) (r : List (F × F)) (S : Schedule F Q)
    (b : ℕ) (input : List (Dual K M)) (forms : List (Dual K (Dual K M))) (gens : List J)

set_option exponentiation.threshold 400

theorem dual_list (main : GI.CFSG) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ (toInner f hJ)) (hd : 2 ≤ finrank K M)
    (hl : l 1 = 1) (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0)
    (hb : (finrank K M)^(48+2*GI.CFSG.Scale.outerPower) ≤ b)
    (hx : Spans K input) (hu : Spans K forms) (hg : listGroup gens = ⊤) :
    FullList (dualAction ρ) b (build f hJ (dualAction ρ) l r S b input forms gens) := by
  apply build_spec f hJ _ l r S b input forms gens main hp hq hm hf hk
    (dual_irreducible ρ _ hi) _ hl hall hn _ hx hu hg
  · rwa [Subspace.dual_finrank_eq]
  · rwa [Subspace.dual_finrank_eq]

end GI.LogSquared.Classical.Polar
