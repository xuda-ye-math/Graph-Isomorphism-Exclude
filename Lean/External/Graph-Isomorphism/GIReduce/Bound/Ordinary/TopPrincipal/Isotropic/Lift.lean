module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Change
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Plane
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Degree

@[expose] public section

/-!
# The fourth projective power over the common extension

A normalized projective chief action yields the full matrix basis.
The exponent divides the dimension of the original slot, so each
extension of degree divisible by that dimension is sufficient.
The normalization is needed only up to projective equivalence.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {K E G V W M : Type} [Field K] [Field E] [Algebra K E] [Group G] [Group M]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module E W]
    {r : ℕ} {τ : ProjectiveRight K M V}

theorem reverse_normalization (σ : ProjectiveRight K G V) (α : G →* MulAut M)
    (hn : ∀ g x, ∃ c : Kˣ, (σ.act g).conj (lift τ x) = (c : K) • lift τ (α g⁻¹ x))
    (g : G) (x : M) : ∃ (y : M) (c : K), Rel (lift τ x) (lift σ g) (lift τ y) c := by
  obtain ⟨c,hc⟩ := hn g (α g x)
  rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply] at hc
  refine ⟨α g x, ↑c⁻¹, LinearMap.ext fun v => ?_⟩
  have hv := DFunLike.congr_fun hc (σ.act g v)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.smul_apply] at hv
  rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp]
  change lift τ x (σ.act g v) = _ • σ.act g (lift τ (α g x) v)
  rw [hv, ← mul_smul, Units.inv_mul, one_smul]

theorem proportional (σ : ProjectiveRight K G V) (σ' : ProjectiveRight E G W)
    (t : (E ⊗[K] V) ≃ₗ[E] W) (g : G) {a : Eˣ}
    (he : ∀ v, σ'.act g (t v) = (a : E) • t ((σ.act g).baseChange K E V V v)) :
    lift σ' g = (a : E) • change t (lift σ g) := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := t.surjective w
  simp only [change, LinearMap.smul_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact he v

namespace Chief

variable [Nontrivial M] [FiniteDimensional K V] [Fact r.Prime] (H : Chief τ r)

include H in
theorem dimension_dvd : r ∣ finrank K V := by
  have : Nontrivial V := H.nontrivial
  let _ := FiniteDimensional.fintypeBasisIndex H.basis
  obtain ⟨x,hx⟩ := exists_ne (1 : M)
  have h : r ∣ Nat.card M := by
    rw [← orderOf_eq_prime (H.exponent x) hx]
    exact orderOf_dvd_natCard x
  rw [Nat.card_eq_fintype_card, ← finrank_eq_card_basis H.basis, finrank_linearMap] at h
  exact ((Fact.out : r.Prime).dvd_mul.mp h).elim id id

include H in
theorem lines [Finite K] [Finite E] (σ : ProjectiveRight K G V) (α : G →* MulAut M)
    (hn : ∀ g x, ∃ c : Kˣ, (σ.act g).conj (lift τ x) = (c : K) • lift τ (α g⁻¹ x))
    (hd : r ∣ finrank K E) (σ' : ProjectiveRight E G W) (t : (E ⊗[K] V) ≃ₗ[E] W)
    (he : ∀ g, ∃ a : Eˣ, ∀ v, σ'.act g (t v) = (a : E) • t ((σ.act g).baseChange K E V V v)) :
    Nonempty (LineBasis (projectiveFour σ')) := by
  have : Nontrivial V := H.nontrivial
  have : FiniteDimensional E W := Module.Finite.equiv t
  have : Nontrivial W := finrank_pos_iff.mp (by
    rw [← t.finrank_eq, finrank_baseChange]
    exact finrank_pos)
  let _ := FiniteDimensional.fintypeBasisIndex H.basis
  refine plane σ' (matrixBasis t H.basis) r ?_ ?_ ?_ ?_
  · intro i j
    rw [matrixBasis_apply, matrixBasis_apply, basis_apply, basis_apply]
    exact ⟨_, (H.relation i j).extend t⟩
  · intro i
    obtain ⟨c,hc⟩ := H.scalar_pow i
    refine ⟨Units.map (algebraMap K E).toMonoidHom c, ?_⟩
    rw [matrixBasis_apply, basis_apply, ← change_pow, hc, change_smul, change_one]
    rfl
  · intro i
    rw [matrixBasis_apply, basis_apply, ← change_pow, H.split E hd, change_one]
  · intro g i
    obtain ⟨a,ha⟩ := he g
    obtain ⟨j,c,hj⟩ := reverse_normalization σ α hn g i
    refine ⟨j,algebraMap K E c,?_⟩
    change Rel _ (lift σ' g) _ _
    rw [matrixBasis_apply, matrixBasis_apply, basis_apply, basis_apply,
      proportional σ σ' t g ha]
    exact (hj.extend t).scale _

end Chief
end GI.Vector.Coordinates.Isotropic
