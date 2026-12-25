module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# A full diagonal algebra in the supplied matrix coordinates

An independent commuting family of full size, split over the working
field, generates the diagonal algebra of its joint eigenbasis. The
eigenbasis is used to prove the statement about matrices, and will
not be needed to compute the algebra's primitive projections.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module

variable {F R I J U : Type} [Field F] [Fintype R] [DecidableEq R]
    [AddCommGroup U] [Module F U] [Fintype J] [DecidableEq J]
    (a : Basis R F U) (b : Basis J F U)

noncomputable def diagonal : (J → F) →ₐ[F] Matrix R R F :=
  ((Matrix.toLinAlgEquiv b).trans (LinearMap.toMatrixAlgEquiv a)).toAlgHom.comp
    (Matrix.diagonalAlgHom F)

theorem diagonal_apply (v : J → F) : diagonal a b v =
    LinearMap.toMatrixAlgEquiv a (Matrix.toLinAlgEquiv b (Matrix.diagonal v)) := rfl

theorem diagonal_injective : Function.Injective (diagonal a b) := by
  intro x y h
  rw [diagonal_apply,diagonal_apply] at h
  exact Matrix.diagonal_injective ((Matrix.toLinAlgEquiv b).injective
    ((LinearMap.toMatrixAlgEquiv a).injective h))

theorem diagonal_of_eigen (T : End F U) (v : J → F) (h : ∀ j, T (b j) = v j • b j) :
    LinearMap.toMatrixAlgEquiv a T = diagonal a b v := by
  rw [diagonal_apply]
  apply congrArg (LinearMap.toMatrixAlgEquiv a)
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  ext i j
  by_cases he : i = j
  · subst i
    simp [LinearMap.toMatrixAlgEquiv_apply,h]
  · simp [LinearMap.toMatrixAlgEquiv_apply,h,he]

theorem single (j : J) : diagonal a b (Pi.single j 1) =
    LinearMap.toMatrixAlgEquiv a (Units.matrix b j j) := by
  symm
  apply diagonal_of_eigen
  intro i
  by_cases h : i = j
  · subst i
    simp [Units.on_basis]
  · simp [Units.on_basis,h]

variable (M : I → Matrix R R F)

abbrev algebra := Algebra.adjoin F (Set.range M)

def item (i : I) : algebra M := ⟨M i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

variable [Fintype I] (hi : LinearIndependent F M)
    (l : I → J → F) (hl : ∀ i, M i = diagonal a b (l i))
    (hn : Fintype.card I = Fintype.card J)

include hi hl hn in
theorem algebra_eq : algebra M = (diagonal a b).range := by
  have hli : LinearIndependent F l := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro u hu
    apply hi u
    simpa only [map_sum,map_smul,← hl,map_zero] using congrArg (diagonal a b) hu
  have hsp : Submodule.span F (Set.range l) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli,finrank_pi,hn]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨l i,(hl i).symm⟩
  · rintro _ ⟨v,rfl⟩
    change diagonal a b v ∈ algebra M
    have hv : v ∈ Submodule.span F (Set.range l) := by rw [hsp]; exact Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [← hl]
      exact (item M i).property
    | zero => rw [map_zero]; exact (algebra M).zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact (algebra M).add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact (algebra M).toSubmodule.smul_mem c hx

noncomputable def coordinates (he : algebra M = (diagonal a b).range) :
    (J → F) ≃ₐ[F] algebra M :=
  (AlgEquiv.ofInjective _ (diagonal_injective a b)).trans (Subalgebra.equivOfEq _ _ he.symm)

omit [Fintype I] in
theorem coordinates_apply (he : algebra M = (diagonal a b).range) (v : J → F) :
    (coordinates a b M he v).val = diagonal a b v := rfl

omit [DecidableEq J] in
theorem independent (h : LinearIndependent F M) : LinearIndependent F (item M) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro u hu
  apply h u
  simpa only [map_sum,map_smul,map_zero] using! congrArg (algebra M).val hu

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
