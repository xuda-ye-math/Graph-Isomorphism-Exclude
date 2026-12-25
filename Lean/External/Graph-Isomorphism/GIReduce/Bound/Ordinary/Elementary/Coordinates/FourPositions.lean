module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Decomposition

@[expose] public section

/-!
# Four ordered indices for a single slot

Convert the balanced binary fourth power to a product indexed by
Fin 4. Naturality on arbitrary tensors lets the four constituent
quotients be chosen independently.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame PiTensorProduct
open scoped TensorProduct

def fourOrder : ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ≃ Fin 4 where
  toFun := Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1))
    (Sum.elim (fun _ => 2) (fun _ => 3))
  invFun := ![.inl (.inl ()),.inl (.inr ()),.inr (.inl ()),.inr (.inr ())]
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by decide

variable (F U V : Type) [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def twoPositions : (U ⊗[F] U) ≃ₗ[F] ⨂[F] _ : Unit ⊕ Unit, U :=
  let e : U ≃ₗ[F] ⨂[F] _ : Unit, U := (subsingletonEquiv (s := fun _ => U) (R := F) ()).symm
  (TensorProduct.congr e e).trans (tmulEquiv F U)

def fourPositions : FourthPower.Space F U ≃ₗ[F] ⨂[F] _ : Fin 4, U :=
  ((TensorProduct.congr (twoPositions F U) (twoPositions F U)).trans (tmulEquiv F U)).trans
    (reindex F (fun _ => U) fourOrder)

theorem fourPositions_inverse (v : Fin 4 → U) :
    (fourPositions F U).symm (tprod F v) =
      (v 0 ⊗ₜ[F] v 1) ⊗ₜ[F] (v 2 ⊗ₜ[F] v 3) := by
  simp only [fourPositions,twoPositions,LinearEquiv.symm_trans_apply,
    reindex_symm,reindex_tprod,tmulEquiv_symm_apply,TensorProduct.congr_symm,
    TensorProduct.congr_tmul,LinearEquiv.symm_symm,subsingletonEquiv_apply_tprod]
  rfl

theorem fourPositions_power (x : U) :
    fourPositions F U (FourthPower.tensor F x) = tprod F (fun _ : Fin 4 => x) := by
  rw [← LinearEquiv.eq_symm_apply,fourPositions_inverse]
  rfl

theorem fourPositions_inverse_move (e : U ≃ₗ[F] V) (z : ⨂[F] _ : Fin 4, U) :
    fourth F e ((fourPositions F U).symm z) = (fourPositions F V).symm
      (PiTensorProduct.congr (fun _ : Fin 4 => e) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul,congr_tprod,fourPositions_inverse,fourth,TensorProduct.congr_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem fourPositions_move (e : U ≃ₗ[F] V) (z : FourthPower.Space F U) :
    fourPositions F V (fourth F e z) =
      PiTensorProduct.congr (fun _ : Fin 4 => e) (fourPositions F U z) := by
  rw [← LinearEquiv.eq_symm_apply,← fourPositions_inverse_move,LinearEquiv.symm_apply_apply]

end GI.Vector.Coordinates
