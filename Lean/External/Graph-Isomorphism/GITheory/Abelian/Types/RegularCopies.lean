module

public import GITheory.Abelian.Types.Regular

@[expose] public section

/-!
# Homogeneity of the image algebra

Every nonzero operator can be detected by one evaluation and a simple
coordinate of the original representation. These observables are
equivariant for the left multiplication action.
-/

namespace GI.Abelian.Types.Regular

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : LinearRight F G V} {τ : LinearRight F G W}

def lifted (τ : LinearRight F G W) : LinearRight F G τ.operators where
  act g := (action τ).act (τ.left.rangeRestrict g)
  act_one x := by rw [map_one,LinearRight.act_one]
  act_mul g h x := by rw [map_mul,LinearRight.act_mul]

theorem lifted_exact (τ : LinearRight F G W) :
    {g | (lifted τ).act g 1 = 1} = (τ.left.ker : Set G) := preimage τ

theorem finite_operators [Finite W] (τ : LinearRight F G W) : Finite τ.operators :=
  Finite.of_injective (fun u : τ.operators => fun x : W => u.val x)
    (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))

variable {n : ℕ} (e : (Fin n → V) ≃ₗ[F] W)
    (he : ∀ (g : G) x, e (fun i => ρ.act g (x i)) = τ.act g (e x))

include he in
theorem separates : Separating (lifted τ) ρ := by
  intro T ht
  have hne : ∃ (x : W) (i : Fin n), e.symm (T.val x) i ≠ 0 := by
    by_contra! hz
    apply ht
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply e.symm.injective
    change e.symm (T.val x) = e.symm 0
    rw [map_zero]
    exact funext (hz x)
  obtain ⟨x,i,hi⟩ := hne
  refine ⟨(LinearMap.proj i).comp (e.symm.toLinearMap.comp (τ.evaluate x)),hi,?_⟩
  intro g y
  change e.symm (τ.act g (y.val x)) i = ρ.act g (e.symm (y.val x) i)
  have h₁ := he g (e.symm (y.val x))
  rw [LinearEquiv.apply_symm_apply] at h₁
  exact congrFun (e.symm_apply_eq.mpr h₁.symm) i

include he in
theorem copies [Finite W] [Nontrivial W] (hs : ρ.Simple) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : (Fin m → V) ≃ₗ[F] τ.operators,
      ∀ (g : G) x, t (fun i => ρ.act g (x i)) = (lifted τ).act g (t x) := by
  have := finite_operators τ
  exact homogeneous hs (separates e he)

end GI.Abelian.Types.Regular
