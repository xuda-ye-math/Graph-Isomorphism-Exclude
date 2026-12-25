module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Tensor
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-!
# Interchanging an indexed tensor product with a pair of copies

Send two pure tensors to the tensor of their positionwise pairs.
This is the equivalence induced by the corresponding bijection of
product bases. It applies also to the empty set of positions.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module PiTensorProduct
open scoped TensorProduct

variable {X : Type} (F : Type) [Field F] (V W : X → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

def combine : ((⨂[F] i, V i) ⊗[F] (⨂[F] i, W i)) →ₗ[F] ⨂[F] i, V i ⊗[F] W i :=
  TensorProduct.lift (PiTensorProduct.map₂ fun i => TensorProduct.mk F (V i) (W i))

theorem combine_pure (x : ∀ i, V i) (y : ∀ i, W i) :
    combine F V W (tprod F x ⊗ₜ[F] tprod F y) = tprod F (fun i => x i ⊗ₜ[F] y i) := by
  rw [combine,TensorProduct.lift.tmul,map₂_tprod_tprod]
  rfl

def pairIndices (I J : X → Type) :
    ((∀ i, I i) × (∀ i, J i)) ≃ (∀ i, I i × J i) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i => (p i).1,fun i => (p i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem combine_basis {I J : X → Type} (b : ∀ i, Basis (I i) F (V i))
    (c : ∀ i, Basis (J i) F (W i)) :
    combine F V W =
      (((Basis.piTensorProduct b).tensorProduct (Basis.piTensorProduct c)).equiv
        (Basis.piTensorProduct fun i => (b i).tensorProduct (c i))
          (pairIndices I J)).toLinearMap := by
  apply ((Basis.piTensorProduct b).tensorProduct (Basis.piTensorProduct c)).ext
  rintro ⟨x,y⟩
  rw [LinearEquiv.coe_toLinearMap,Basis.equiv_apply,Basis.tensorProduct_apply,
    Basis.piTensorProduct_apply,Basis.piTensorProduct_apply,combine_pure,
    Basis.piTensorProduct_apply]
  simp only [pairIndices,Equiv.coe_fn_mk,Basis.tensorProduct_apply]

theorem combine_bijective : Function.Bijective (combine F V W) := by
  rw [combine_basis F V W (fun i => Module.Free.chooseBasis F (V i))
    (fun i => Module.Free.chooseBasis F (W i))]
  exact LinearEquiv.bijective _

def interchange : ((⨂[F] i, V i) ⊗[F] (⨂[F] i, W i)) ≃ₗ[F] ⨂[F] i, V i ⊗[F] W i :=
  LinearEquiv.ofBijective _ (combine_bijective F V W)

theorem interchange_pure (x : ∀ i, V i) (y : ∀ i, W i) :
    interchange F V W (tprod F x ⊗ₜ[F] tprod F y) = tprod F (fun i => x i ⊗ₜ[F] y i) :=
  combine_pure F V W x y

theorem product_dimension [∀ i, Module.Finite F (V i)] :
    finrank F (⨂[F] i, V i) = ∏ i, finrank F (V i) := by
  classical
  rw [finrank_eq_card_basis (Basis.piTensorProduct fun i => Module.finBasis F (V i)),
    Fintype.card_pi]
  simp only [Fintype.card_fin]

end GI.Vector.Coordinates
