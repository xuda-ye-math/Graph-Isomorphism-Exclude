module

public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

/-!
# Fourth powers after extension of scalars

Distributing base change over both pairs gives an equivalence on the
entire tensor space. The inclusion of the original space has a linear
left inverse over the original field, obtained by sending one to one.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.FourthPower

open Module TensorProduct

variable (K D V : Type*) [Field K] [Field D] [Algebra K D]
    [AddCommGroup V] [Module K V]

def distribute : (D ⊗[K] Space K V) ≃ₗ[D] Space D (D ⊗[K] V) :=
  let pair := AlgebraTensorModule.distribBaseChange K D V V
  (AlgebraTensorModule.distribBaseChange K D (V ⊗[K] V) (V ⊗[K] V)).trans
    (TensorProduct.congr pair pair)

def extend : Space K V →ₗ[K] Space D (D ⊗[K] V) :=
  ((distribute K D V).toLinearMap.restrictScalars K).comp (TensorProduct.mk K D _ 1)

theorem extend_injective : Function.Injective (extend K D V) := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : D) ≠ 0)
  let project := (TensorProduct.lid K (Space K V)).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id : Space K V →ₗ[K] Space K V))
  have left (x : Space K V) : project (1 ⊗ₜ[K] x) = x := by
    simp only [project,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,hf,one_smul]
  intro x y h
  have he : (1 : D) ⊗ₜ[K] x = (1 : D) ⊗ₜ[K] y := (distribute K D V).injective h
  rw [← left x,he,left]

theorem extended_dimension :
    finrank D (Space D (D ⊗[K] V)) = finrank K V ^ 4 := by
  rw [dimension,finrank_baseChange]

variable {V}

theorem extend_tensor (x : V) :
    extend K D V (tensor K x) = tensor D ((1 : D) ⊗ₜ[K] x) := by
  change distribute K D V (1 ⊗ₜ[K] tensor K x) = _
  simp only [distribute,tensor,LinearEquiv.trans_apply,
    AlgebraTensorModule.distribBaseChange_tmul,TensorProduct.congr_tmul]

theorem extended_eq_iff (x y : V) :
    tensor D ((1 : D) ⊗ₜ[K] x) = tensor D ((1 : D) ⊗ₜ[K] y) ↔
      tensor K x = tensor K y := by
  rw [← extend_tensor,← extend_tensor,(extend_injective K D V).eq_iff]

theorem extended_scalar_iff (x y : V) :
    tensor D ((1 : D) ⊗ₜ[K] x) = tensor D ((1 : D) ⊗ₜ[K] y) ↔
      ∃ a : K, a^4 = 1 ∧ x = a • y :=
  (extended_eq_iff K D x y).trans (tensor_eq_iff x y)

end GI.Vector.Affine.Frame.FourthPower
