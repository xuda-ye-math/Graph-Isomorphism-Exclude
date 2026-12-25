module

public import GITheory.LogSquared.Models.PolarTest
public import GITheory.Group.Classification.Bridge.Classical.Orthogonal

@[expose] public section

/-!
# Recovering the projective derived group after a change of basis
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open Module

variable {U V : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem isometry_map (Q : QuadraticForm F V) (e : U ≃ₗ[F] V) :
    (Orthogonal.group (Q.comp e.toLinearMap)).map (Orthogonal.transport e).toMonoidHom =
      Orthogonal.group Q := by
  ext g
  rw [Subgroup.mem_map_equiv, Orthogonal.mem_group, Orthogonal.mem_group]
  change (∀ x, Q (e (e.symm (g (e x)))) = Q (e x)) ↔ _
  simp only [LinearEquiv.apply_symm_apply]
  exact ⟨fun h y => by obtain ⟨x,rfl⟩ := e.surjective y; exact h x,
    fun h x => h (e x)⟩

theorem change_basis (Q : QuadraticForm F V) (e : U ≃ₗ[F] V) :
    Nonempty (Orthogonal.omegaGroup (Q.comp e.toLinearMap) ≃* Orthogonal.omegaGroup Q) := by
  have h : (Orthogonal.omegaGroup (Q.comp e.toLinearMap)).map
      (Orthogonal.transport e).toMonoidHom = Orthogonal.omegaGroup Q := by
    rw [Orthogonal.omegaGroup,Subgroup.map_commutator,isometry_map]
  exact ⟨((Orthogonal.transport e).subgroupMap _).trans (MulEquiv.subgroupCongr h)⟩

theorem polar_basis [FiniteDimensional F U] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (h : Q.polarBilin.Nondegenerate) (e : U ≃ₗ[F] V) :
    (Q.comp e.toLinearMap).polarBilin.Nondegenerate := by
  rw [polar_iff] at h ⊢
  intro x hx
  apply e.injective
  rw [map_zero]
  apply h
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  simpa only [QuadraticMap.comp_apply, map_add, LinearEquiv.coe_coe] using hx y

theorem polar_model [Finite V] [DecidableEq F] {u : List F} (hu : ∀ x, x ∈ u)
    {Q : QuadraticForm F V} (h : Q.polarBilin.Nondegenerate)
    (w : Central (Orthogonal.omegaGroup Q) ≃* T) :
    ∃ A ∈ formCandidates u (finrank F V),
      Nonempty (Central (Simple.ClassicalBridge.matrixOmega (quadratic A)) ≃* T) := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let e := (Module.finBasis F V).equivFun.symm
  let B := Q.comp e.toLinearMap
  obtain ⟨A,hA,he⟩ := (formCandidates_spec hu B).mpr (polar_basis h e)
  refine ⟨A,hA,?_⟩
  rw [he]
  obtain ⟨f⟩ := change_basis Q e
  let g := (Simple.ClassicalBridge.columns.symm.subgroupMap _).trans
    (MulEquiv.subgroupCongr (Simple.ClassicalBridge.omega_map B))
  exact change_cover w (f.symm.trans g)

end GI.LogSquared.Models

