module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Relative

@[expose] public section

/-!
# A matrix decomposition over the relative centralizer

Compute every operator as a sum of matrix units on the first factor
times endomorphisms of the multiplicity space.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F T U : Type} [Field F] [AddCommGroup T] [Module F T]
    [AddCommGroup U] [Module F U] (φ : End F T →ₐ[F] End F U)

def entry (a : End F U) (d : T →ₗ[F] F) (x : T) : End F (multiplicity φ) :=
  (matrixColumn φ d).comp (a.comp ((multiplicity φ).subtype.flip x))

theorem entry_apply (a : End F U) (d : T →ₗ[F] F) (x : T) (m : multiplicity φ) :
    entry φ a d x m = matrixColumn φ d (a (m.val x)) := rfl

variable [Module.Finite F T]

private theorem column_sum (u : U) :
    (∑ i, (matrixColumn φ ((finBasis F T).coord i) u).val (finBasis F T i)) = u := by
  simpa only [expand_apply,map_sum,evaluate_pure] using evaluate_expand φ u

private theorem block_apply (a : End F U) (d : T →ₗ[F] F) (x : T)
    (m : multiplicity φ) (t : T) :
    (∑ i, φ (d.smulRight (finBasis F T i)) *
      relative φ (entry φ a ((finBasis F T).coord i) x)) (m.val t) = d t • a (m.val x) := by
  rw [LinearMap.sum_apply]
  simp only [mul_apply_eq_comp,relative_apply,← intertwine,LinearMap.smulRight_apply,
    map_smul,entry_apply,← Finset.smul_sum,column_sum]

theorem blocks (a : End F U) :
    a = ∑ j, ∑ i, φ (((finBasis F T).coord j).smulRight (finBasis F T i)) *
      relative φ (entry φ a ((finBasis F T).coord i) (finBasis F T j)) := by
  apply on_columns φ
  intro m t
  rw [LinearMap.sum_apply]
  simp only [block_apply,Basis.coord_apply,← map_smul,← map_sum,Basis.sum_repr]

theorem relative_generates : φ.range ⊔ (relative φ).range = ⊤ := by
  refine top_unique fun a _ => ?_
  let C := φ.range ⊔ (relative φ).range
  have h (x : End F T) (y : End F (multiplicity φ)) : φ x * relative φ y ∈ C :=
    C.mul_mem ((le_sup_left : φ.range ≤ C) ⟨x,rfl⟩)
      ((le_sup_right : (relative φ).range ≤ C) ⟨y,rfl⟩)
  rw [blocks φ a]
  exact C.sum_mem fun _ _ => C.sum_mem fun _ _ => h _ _

end GI.Vector.Coordinates.Decompose
