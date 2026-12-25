module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Split

@[expose] public section

/-!
# Supplying the spanning proof from independent split operators

The matrix list consists of one operator per ambient dimension. Its
span is the whole algebra it generates, by the existence of a common
eigenbasis and the dimension of the diagonal algebra.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Spectrum

open Module GI.FiniteAlgebra

variable {F R I J U : Type} [Field F] [Fintype R] [DecidableEq R]
    [AddCommGroup U] [Module F U] [Fintype I]
    (a : Basis R F U) (M : I → Matrix R R F) (T : I → End F U)
    (hM : ∀ i, M i = LinearMap.toMatrixAlgEquiv a (T i))
    (hi : LinearIndependent F T) (hn : Fintype.card I = finrank F U)
    (hc : ∀ i j, Commute (T i) (T j))

include hM hi in
omit [Fintype I] in
theorem matrices_independent : LinearIndependent F M := by
  rw [show M = (LinearMap.toMatrixAlgEquiv a).toLinearMap ∘ T from funext hM]
  exact hi.map' _ (LinearMap.ker_eq_bot.mpr (LinearMap.toMatrixAlgEquiv a).injective)

include hM hc in
omit [Fintype I] in
theorem matrices_commute : (Set.range M).Pairwise Commute := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  rw [hM,hM]
  exact (hc i j).map (LinearMap.toMatrixAlgEquiv a)

section Diagonal

variable [Fintype J] [DecidableEq J] (b : Basis J F U)
    (l : I → J → F) (hl : ∀ i j, T i (b j) = l i j • b j)

include hM hi hn hl in
theorem diagonal_eq : algebra M = (diagonal a b).range :=
  algebra_eq a b M (matrices_independent a M T hM hi) l
    (fun i => (hM i).trans (diagonal_of_eigen a b (T i) (l i) (hl i)))
    (hn.trans (finrank_eq_card_basis b))

include hM hi hn hl in
theorem operator_span : Submodule.span F (Set.range (item M)) = ⊤ := by
  have he := diagonal_eq a M T hM hi hn b l hl
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (independent M (matrices_independent a M T hM hi)),
    ← (coordinates a b M he).toLinearEquiv.finrank_eq,finrank_pi,hn,finrank_eq_card_basis b]

include hM hi hn hl in
theorem unit_span (j : J) : Units.matrix b j j ∈ Submodule.span F (Set.range T) := by
  let e := coordinates a b M (diagonal_eq a M T hM hi hn b l hl)
  have h (A : algebra M) (hA : A ∈ Submodule.span F (Set.range (item M))) :
      Matrix.toLinAlgEquiv a A.val ∈ Submodule.span F (Set.range T) := by
    induction hA using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      change Matrix.toLinAlgEquiv a (M i) ∈ _
      rw [hM,Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero =>
      change Matrix.toLinAlgEquiv a 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      change Matrix.toLinAlgEquiv a (x.val + y.val) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      change Matrix.toLinAlgEquiv a (c • x.val) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  have hz := h (e (Pi.single j 1)) (by
    rw [operator_span a M T hM hi hn b l hl]
    exact Submodule.mem_top)
  change Matrix.toLinAlgEquiv a (diagonal a b (Pi.single j 1)) ∈ _ at hz
  rwa [single,Matrix.toLinAlgEquiv_toMatrixAlgEquiv] at hz

end Diagonal

variable [Finite F] [FiniteDimensional F U] (hp : ∀ i, T i ^ (Nat.card F - 1) = 1)

include hM hi hn hc hp in
theorem rows_span {xs : List I} (hx : Listing xs) : rowSpan F (xs.map (item M)) = ⊤ := by
  classical
  obtain ⟨J,b,l,hl⟩ := Isotropic.eigenbasis T hc hp
  let _ := FiniteDimensional.fintypeBasisIndex b
  apply top_unique
  rw [← operator_span a M T hM hi hn b l hl]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact row_mem (List.mem_map.mpr ⟨i,hx.full i,rfl⟩)

end GI.Vector.Coordinates.Decompose.Effective.Spectrum
