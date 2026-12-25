module

public import GITheory.LogSquared.Positions.SocleTest
public import GITheory.LogSquared.Positions.PrimeTest

@[expose] public section

/-!
# The residual primitive test has a self-centralizing kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

def natural (J : Subgroup (V ≃ₗ[E] V)) : RightAction J V where
  act x g := g.val.symm x
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem natural_faithful : (natural J).toPerm.ker = ⊥ := by
  apply bot_unique
  intro g hg
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact (g.val.symm_apply_eq.mp ((RightAction.ker_iff_fixed _ g).mp hg x)).symm

theorem natural_fix (g : J) (x : V) (h : g.val x = x) : (natural J).act x g = x :=
  g.val.symm_apply_eq.mpr h.symm

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem pair_sees (p : J →* T) (hp : Function.Surjective p)
    (hc : ¬ Subgroup.centralizer (p.ker : Set J) ≤ p.ker) (hn : 2 ≤ n) :
    Sees p n := by
  obtain ⟨x,y,t,h⟩ := pair_test (natural J) p hp (natural_faithful.le.trans bot_le) hc
  exact ⟨[x,y],hn,t,fun g hg => h g (natural_fix _ _ (hg x (by simp)))
    (natural_fix _ _ (hg y (by simp)))⟩

def Residual (n : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {T V : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] (J : Subgroup (V ≃ₗ[ZMod p] V)),
    Linear.Primitive J → ∀ q : J →* T, Function.Surjective q →
    Subgroup.centralizer (q.ker : Set J) ≤ q.ker → Sees q n

theorem prime_of_residual (base : Residual n) (hn : 2 ≤ n) : PrimeTest n := by
  intro p _ T V _ _ _ _ _ _ J hj q hq
  by_cases hc : Subgroup.centralizer (q.ker : Set J) ≤ q.ker
  · exact base p J hj q hq hc
  · exact pair_sees q hq hc hn

end Test

theorem Named.fourteen_of_residual {G I : Type} [Group G] (A : Named G I)
    [∀ i, Finite (A.E i)] (base : Test.Residual 14) : A.Fourteen :=
  A.fourteen_of_prime (Test.prime_of_residual base (by decide))

end GI.LogSquared.Positions
end

