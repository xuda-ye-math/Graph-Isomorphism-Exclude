module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourPieces
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units

@[expose] public section

/-!
# Factoring tensor products through local quotients

A map preserving a quotient and annihilating its kernel factors through
that quotient. The tensor product of the resulting factorizations has
the same two properties. These statements also hold for the balanced
fourth power after transporting its four ordered positions.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame Module PiTensorProduct
open scoped TensorProduct

variable {F U W : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W]

def PreservesQuotient (q : U →ₗ[F] W) (T : End F U) : Prop :=
  (∀ v, q (T v) = q v) ∧ (∀ v, q v = 0 → T v = 0)

namespace PreservesQuotient

variable {q : U →ₗ[F] W} {T : End F U}

theorem along {D : Type} [AddCommGroup D] [Module F D]
    (h : PreservesQuotient q T) (e : D →ₗ[F] U) (he : Function.Injective e)
    (A : End F D) (ha : ∀ v, e (A v) = T (e v)) :
    PreservesQuotient (q.comp e) A := by
  constructor
  · intro v
    rw [LinearMap.comp_apply,ha,h.1,LinearMap.comp_apply]
  intro v hv
  apply he
  rw [ha,map_zero]
  exact h.2 (e v) hv

theorem unit {J : Type} (b : Basis J F U) (j : J) :
    PreservesQuotient (b.coord j) (Decompose.Units.matrix b j j) := by
  constructor
  · intro v
    change b.coord j ((b.coord j v) • b j) = _
    simp [Basis.coord_apply]
  intro v hv
  change (b.coord j v) • b j = 0
  rw [hv,zero_smul]

variable {X : Type} {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (B : ∀ i, Pieces F (V i)) (l : Pieces.Label B) (A : ∀ i, End F (V i))

theorem product (h : ∀ i, PreservesQuotient ((B i).q (l i)) (A i)) :
    PreservesQuotient (Pieces.project B l) (PiTensorProduct.map A) := by
  let r := fun i => (B i).q (l i)
  let s := fun i => (A i).comp ((B i).lift (l i))
  have hr (i : X) : (r i).comp (A i) = r i := LinearMap.ext (h i).1
  have hs (i : X) : (s i).comp (r i) = A i := by
    apply LinearMap.ext
    intro v
    change A i ((B i).lift (l i) ((B i).q (l i) v)) = A i v
    rw [← sub_eq_zero,← map_sub]
    apply (h i).2
    rw [map_sub,Pieces.lift_eq,sub_self]
  have he : (PiTensorProduct.map r).comp (PiTensorProduct.map A) = PiTensorProduct.map r := by
    rw [← PiTensorProduct.map_comp]
    exact congrArg PiTensorProduct.map (funext hr)
  have hf : (PiTensorProduct.map s).comp (PiTensorProduct.map r) = PiTensorProduct.map A := by
    rw [← PiTensorProduct.map_comp]
    exact congrArg PiTensorProduct.map (funext hs)
  exact ⟨LinearMap.congr_fun he, fun v hv => (LinearMap.congr_fun hf v).symm.trans
    ((congrArg (PiTensorProduct.map s) hv).trans (map_zero _))⟩

def balanced (a : Fin 4 → End F U) : End F (FourthPower.Space F U) :=
  TensorProduct.map (TensorProduct.map (a 0) (a 1)) (TensorProduct.map (a 2) (a 3))

theorem balanced_inverse (a : Fin 4 → End F U) (z : ⨂[F] _ : Fin 4, U) :
    balanced a ((fourPositions F U).symm z) =
      (fourPositions F U).symm (PiTensorProduct.map a z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul,PiTensorProduct.map_tprod,fourPositions_inverse,
      balanced,TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem four (P : Pieces F U) (label : Fin 4 → P.I) (a : Fin 4 → End F U)
    (h : ∀ i, PreservesQuotient (P.q (label i)) (a i)) :
    PreservesQuotient (P.four.q label) (balanced a) := by
  apply (product P.copies label a h).along (fourPositions F U).toLinearMap
    (fourPositions F U).injective
  intro v
  change fourPositions F U (balanced a v) = _
  rw [← LinearEquiv.eq_symm_apply,← balanced_inverse]
  exact congrArg (balanced a) ((fourPositions F U).symm_apply_apply v).symm

end PreservesQuotient
end GI.Vector.Coordinates

end
