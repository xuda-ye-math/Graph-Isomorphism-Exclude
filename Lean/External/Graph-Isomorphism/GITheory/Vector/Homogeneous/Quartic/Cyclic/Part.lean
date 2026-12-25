module

public import GITheory.Vector.Homogeneous.Quartic.Scalar.Field
public import GITheory.Abelian.Types.Action
public import GITheory.Vector.Affine.Normal

@[expose] public section

/-!
# Faithful submodules and the scalar algebra

In a homogeneous semisimple restriction, the commutant translates of any
nonzero stable subspace span the entire module. Thus any element of the
group algebra vanishing on that subspace vanishes everywhere. Apply this
to a group element minus the identity and to the kernel of an operator
from an abelian subgroup.
-/

namespace GI.Quartic

open GI.FiniteAlgebra GI.Vector.Affine GI.Abelian.Types Module GI.FiniteAlgebra.Solvable

variable {F K U : Type} [Field F] [Group K] [AddCommGroup U] [Module F U]
    [Finite U] [Nontrivial U] {ρ : LinearRight F K U} {A : Subgroup K} [A.Normal]
    (hs : ρ.Simple) (h1 : Subsingleton (Index ρ A))

include hs h1

theorem hull_top {W : Submodule F U} (hw : W ≠ ⊥) (hi : StableOn ρ A W) :
    hull ρ A W = ⊤ := by
  have := finite_commutant ρ A
  obtain ⟨a⟩ := GI.Abelian.Types.nonempty ρ A
  have ha : part a = ⊤ := by
    apply top_unique
    rw [← parts_span (ρ.intertwiners A)]
    exact iSup_le fun b => (congrArg part (h1.elim b a)).le
  exact (part_minimal (semisimple_normal hs A) a (hull_stable hi) (hull_fully _ _ _)
    (le_top.trans ha.ge) (fun he => hw (bot_unique ((le_hull ρ A W).trans he.le)))).trans ha

variable {σ : K →* (U ≃ₗ[F] U)} (ha : ∀ g, ρ.act g = (σ g⁻¹).toLinearMap)

include ha

theorem annihilator {f : End F U} (hf : f ∈ Scalar.algebra σ A)
    {W : Submodule F U} (hw : W ≠ ⊥)
    (hi : ∀ g ∈ A, ∀ x ∈ W, σ g x ∈ W) (hz : W ≤ f.ker) : f = 0 := by
  have hi' : StableOn ρ A W := by
    intro g hg x hx
    rw [ha]
    exact hi _ (A.inv_mem hg) x hx
  have hl : hull ρ A W ≤ f.ker := by
    apply iSup_le
    intro T
    have hc : Commute T.val f := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hf
      rintro _ ⟨g,hg,rfl⟩
      have he := (ρ.intertwines_iff _ _).mp T.property _ (A.inv_mem hg)
      rw [ha,inv_inv] at he
      exact he.symm
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (LinearMap.congr_fun hc.symm.eq x).trans
      ((congrArg T.val (LinearMap.mem_ker.mp (hz hx))).trans (map_zero T.val))
  rw [hull_top hs h1 hw hi',top_le_iff,LinearMap.ker_eq_top] at hl
  exact hl

theorem faithful_submodule (hf : Function.Injective σ) (W : Submodule F U) (hw : W ≠ ⊥)
    (hi : ∀ g ∈ A, ∀ x ∈ W, σ g x ∈ W) (g : K) (hg : g ∈ A)
    (hfix : ∀ x ∈ W, σ g x = x) : g = 1 := by
  have he : (σ g).toLinearMap - 1 = 0 := by
    apply annihilator hs h1 ha
      ((Scalar.algebra σ A).sub_mem (Scalar.mem σ A hg) (Scalar.algebra σ A).one_mem) hw hi
    exact fun x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hfix x hx))
  apply hf
  rw [map_one]
  exact LinearEquiv.toLinearMap_injective (sub_eq_zero.mp he)

theorem scalar_injective [IsMulCommutative A] (f : End F U) (hf : f ∈ Scalar.algebra σ A)
    (hn : f ≠ 0) : Function.Injective f := by
  have := Scalar.abelian σ A
  apply LinearMap.ker_eq_bot.mp
  by_contra hw
  refine hn (annihilator hs h1 ha hf hw ?_ le_rfl)
  intro g hg x hx
  apply LinearMap.mem_ker.mpr
  exact (LinearMap.congr_fun (setLike_mul_comm hf (Scalar.mem σ A hg)) x).trans
    ((congrArg (σ g).toLinearMap (LinearMap.mem_ker.mp hx)).trans (map_zero _))

end GI.Quartic
