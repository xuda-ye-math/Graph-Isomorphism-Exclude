module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# The kernel of a normalizer on a perfect projective image

The discrepancy between two projective lifts is a character of
the perfect factor. Its triviality gives exact commutation on a
spanning set of matrices and hence on the entire matrix algebra.
No linear covering action for the factor is required.
-/

namespace GI.Vector.Coordinates.Normalized

open GI.FiniteAlgebra Module

variable {F T H V : Type} [Field F] [Group T] [Group H] [AddCommGroup V] [Module F V]
    (τ : ProjectiveRight F T V) (σ : ProjectiveRight F H V) (α : H →* MulAut T)

theorem discrepancy_mul [Nontrivial V] (L : V ≃ₗ[F] V) (c : T → Fˣ)
    (hc : ∀ t v, L (τ.act t v) = (c t : F) • τ.act t (L v)) (t u : T) :
    c (t*u) = c t * c u := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have h := hc (t*u) x
  obtain ⟨a, ha⟩ := τ.act_mul t u
  rw [ha, ha, map_smul, hc, hc, map_smul, smul_comm (a : F) (c u : F),
    smul_comm (a : F) (c t : F), smul_comm (c u : F) (c t : F), ← mul_smul] at h
  apply Units.ext
  rw [Units.val_mul]
  have hn := smul_ne_zero a.ne_zero ((τ.act u).map_ne_zero_iff.mpr
    ((τ.act t).map_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx)))
  exact smul_left_injective F hn h.symm

variable [Group.IsPerfect T]

theorem fixes_lifts (L : V ≃ₗ[F] V)
    (h : ∀ t, ∃ c : Fˣ, L.conj (τ.act t).toLinearMap = (c : F) • (τ.act t).toLinearMap)
    (t : T) : L.conj (τ.act t).toLinearMap = (τ.act t).toLinearMap := by
  by_cases hs : Subsingleton V
  · exact LinearMap.ext fun _ => hs.elim _ _
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hs
  choose c hc using h
  have hu (a : T) (x : V) : L (τ.act a x) = (c a : F) • τ.act a (L x) := by
    have hh := LinearMap.congr_fun (hc a) (L x)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hh
    exact hh
  let χ : T →* Fˣ := MonoidHom.mk' c (discrepancy_mul τ L c hu)
  have hχ : c t = 1 := Group.Abelianization.commutator_le_ker χ Group.IsPerfect.mem_commutator
  rw [hc, hχ, Units.val_one, one_smul]

theorem perfect_kernel
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (hn : ∀ g t, ∃ c : Fˣ, (σ.act g).conj (τ.act t).toLinearMap =
      (c : F) • (τ.act (α g⁻¹ t)).toLinearMap) :
    ScalarKernel σ α := by
  intro g hg
  have hu : (σ.act g).conj.toLinearMap = LinearMap.id := by
    apply LinearMap.ext_on_range hf
    intro t
    apply fixes_lifts τ (σ.act g)
    intro u
    simpa only [map_inv, hg, inv_one, MulAut.one_apply] using hn g u
  apply Decompose.scalar (σ.act g) (LinearEquiv.refl F V)
  intro M
  exact LinearMap.congr_fun hu M

omit [Group.IsPerfect T] in
theorem simple_of_span
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤)
    (U : Submodule F V) (hU : ∀ t, ∀ v ∈ U, τ.act t v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F hn
  right
  apply top_unique
  intro y _
  have he : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) ≤
      U.comap (LinearMap.applyₗ x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact hU t x hx
  rw [hf] at he
  have hy : (φ.smulRight y) x ∈ U := he (Submodule.mem_top (x := φ.smulRight y))
  rwa [LinearMap.smulRight_apply, hφ, one_smul] at hy

end GI.Vector.Coordinates.Normalized
