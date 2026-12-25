module

public import GITheory.LogSquared.Classical.Readout
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-!
# The ground-field fourth power inside the extended fourth power

A scalar extension carries every basis coordinate to its image under
the field embedding. The identity persists after tensoring two copies.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {E K X V ι : Type*} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [AddCommGroup V] [Module K V]
    (j : X →ₛₗ[algebraMap E K] V)

def BasisExtension (b : Basis ι E X) (c : Basis ι K V) :=
  ∀ x i, c.repr (j x) i = algebraMap E K (b.repr x i)

theorem BasisExtension.injective {b : Basis ι E X} {c : Basis ι K V} (h : BasisExtension j b c) :
    Function.Injective j := by
  intro x y he
  apply b.repr.injective
  ext i
  apply (algebraMap E K).injective
  rw [← h,← h,he]

theorem BasisExtension.square {b : Basis ι E X} {c : Basis ι K V} (h : BasisExtension j b c) :
    BasisExtension (TensorProduct.map j j) (b.tensorProduct b) (c.tensorProduct c) := by
  rintro t ⟨i,k⟩
  induction t with
  | tmul x y =>
    rw [TensorProduct.map_tmul,Basis.tensorProduct_repr_tmul_apply,
      Basis.tensorProduct_repr_tmul_apply,h,h,smul_eq_mul,smul_eq_mul,map_mul]
  | add x y hx hy => rw [map_add,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy,map_add]

variable {G : Type*} [Group G] (τ : G →* (X ≃ₗ[E] X)) (ρ : G →* (V ≃ₗ[K] V))

theorem square_natural (h : ∀ g x, j (τ g x) = ρ g (j x)) (g : G) (x : X ⊗[E] X) :
    TensorProduct.map j j (squareAction τ g x) = squareAction ρ g (TensorProduct.map j j x) := by
  induction x with
  | tmul x y =>
    change TensorProduct.map j j (TensorProduct.congr (τ g) (τ g) (x ⊗ₜ[E] y)) =
      TensorProduct.congr (ρ g) (ρ g) _
    rw [congr_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,congr_tmul,h,h]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

variable (K) in
noncomputable def extendVector : X →ₛₗ[algebraMap E K] K ⊗[E] X where
  toFun x := (1 : K) ⊗ₜ[E] x
  map_add' := fun x y => tmul_add _ _ _
  map_smul' := fun a x => by
    rw [tmul_smul,IsScalarTower.algebraMap_smul]

variable (K) in
theorem extend_vector (b : Basis ι E X) : BasisExtension (extendVector K) b (b.baseChange K) := by
  intro x i
  change (b.baseChange K).repr ((1 : K) ⊗ₜ[E] x) i = _
  rw [Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

end GI.LogSquared.Classical.Twist.Data
