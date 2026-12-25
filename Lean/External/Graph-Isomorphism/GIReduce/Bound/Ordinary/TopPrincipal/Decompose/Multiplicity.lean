module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

/-!
# Recovering a module from its multiplicity space

The multiplicity space consists of maps intertwining the identity
representation of a full matrix algebra with its action on a module.
Evaluation has an explicit inverse given by the dual basis.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module
open scoped TensorProduct

variable {F T U : Type} [Field F] [AddCommGroup T] [Module F T]
    [AddCommGroup U] [Module F U] (φ : End F T →ₐ[F] End F U)

def multiplicity : Submodule F (T →ₗ[F] U) where
  carrier := {m | ∀ A : End F T, ∀ t, m (A t) = φ A (m t)}
  add_mem' := by
    intro x y hx hy A t
    simp only [LinearMap.add_apply,hx A t,hy A t,map_add]
  zero_mem' := fun A _ => (map_zero (φ A)).symm
  smul_mem' := by
    intro a x hx A t
    simp only [LinearMap.smul_apply,hx A t,map_smul]

theorem intertwine (m : multiplicity φ) (A : End F T) (t : T) :
    m.val (A t) = φ A (m.val t) :=
  m.property A t

def evaluate : (T ⊗[F] multiplicity φ) →ₗ[F] U :=
  TensorProduct.lift (multiplicity φ).subtype.flip

theorem evaluate_pure (t : T) (m : multiplicity φ) :
    evaluate φ (t ⊗ₜ[F] m) = m.val t := rfl

def matrixColumn (d : T →ₗ[F] F) : U →ₗ[F] multiplicity φ :=
  (LinearMap.flip (φ.toLinearMap.comp (LinearMap.smulRightₗ d))).codRestrict
    (multiplicity φ) (by
      intro u A t
      change φ (d.smulRight (A t)) u = φ A (φ (d.smulRight t) u)
      rw [← mul_apply_eq_comp,← map_mul]
      have h : d.smulRight (A t) = A * d.smulRight t := by
        ext x
        simp only [LinearMap.smulRight_apply,mul_apply_eq_comp,map_smul]
      rw [h])

theorem matrixColumn_intertwiner (d : T →ₗ[F] F) (m : multiplicity φ) (t : T) :
    matrixColumn φ d (m.val t) = (d t) • m := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change φ (d.smulRight x) (m.val t) = d t • m.val x
  rw [← intertwine,LinearMap.smulRight_apply,map_smul]

variable [Module.Finite F T]

def expand : U →ₗ[F] T ⊗[F] multiplicity φ :=
  let b := finBasis F T
  ∑ i, (TensorProduct.mk F T (multiplicity φ) (b i)).comp (matrixColumn φ (b.coord i))

theorem expand_apply (u : U) :
    expand φ u = ∑ i, finBasis F T i ⊗ₜ[F] matrixColumn φ ((finBasis F T).coord i) u := by
  unfold expand
  rw [LinearMap.sum_apply]
  rfl

theorem evaluate_expand (u : U) : evaluate φ (expand φ u) = u := by
  let b := finBasis F T
  have h : (∑ i, (b.coord i).smulRight (b i)) = (1 : End F T) := by
    apply LinearMap.ext
    intro t
    rw [LinearMap.sum_apply]
    exact b.sum_repr t
  rw [expand_apply,map_sum]
  change (∑ i, φ ((b.coord i).smulRight (b i)) u) = u
  rw [← LinearMap.sum_apply,← map_sum,h,map_one,one_apply_eq_self]

theorem expand_evaluate (x : T ⊗[F] multiplicity φ) :
    expand φ (evaluate φ x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul t m =>
    rw [evaluate_pure,expand_apply]
    simp only [matrixColumn_intertwiner,← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul,Basis.coord_apply,Basis.sum_repr]

def evaluateEquiv : (T ⊗[F] multiplicity φ) ≃ₗ[F] U :=
  LinearEquiv.ofLinearMap (evaluate φ) (expand φ)
    (LinearMap.ext (evaluate_expand φ)) (LinearMap.ext (expand_evaluate φ))

theorem evaluateEquiv_pure (t : T) (m : multiplicity φ) :
    evaluateEquiv φ (t ⊗ₜ[F] m) = m.val t := rfl

end GI.Vector.Coordinates.Decompose
