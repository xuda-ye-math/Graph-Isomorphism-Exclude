module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Pure fourth tensor powers

A contraction with one common functional on three positions determines
the input up to a fourth root of unity. This works in every characteristic,
including characteristic two, and includes the zero vector.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.FourthPower

open Module TensorProduct

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

abbrev Space := (V ⊗[K] V) ⊗[K] (V ⊗[K] V)

theorem dimension : finrank K (Space K V) = finrank K V ^ 4 := by
  simp only [Space,finrank_tensorProduct]
  rw [show 4 = 2 + 2 from rfl,pow_add,sq]

variable {V}

def tensor (x : V) : Space K V :=
  (x ⊗ₜ[K] x) ⊗ₜ[K] (x ⊗ₜ[K] x)

theorem tensor_zero : tensor K (0 : V) = 0 := by
  rw [tensor,zero_tmul,zero_tmul]

theorem tensor_smul (a : K) (x : V) : tensor K (a • x) = a^4 • tensor K x := by
  rw [tensor,tensor,smul_tmul_smul,smul_tmul_smul,show 4 = 2 + 2 from rfl,pow_add,sq]

variable {K}

def contract (f : Dual K V) : Space K V →ₗ[K] V :=
  let pair := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map f f)
  let tail := (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map f LinearMap.id)
  (TensorProduct.lid K V).toLinearMap.comp (TensorProduct.map pair tail)

theorem contract_tensor (f : Dual K V) (x : V) :
    contract f (tensor K x) = (f x)^3 • x := by
  simp only [contract,tensor,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,LinearMap.id_apply,smul_eq_mul]
  rw [smul_smul,pow_succ,sq]

theorem contract_eq {x y : V} (h : tensor K x = tensor K y) (f : Dual K V) :
    (f x)^3 • x = (f y)^3 • y := by
  rw [← contract_tensor,← contract_tensor,h]

theorem tensor_eq_zero_iff (x : V) : tensor K x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ tensor_zero K⟩
  by_contra hx
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hx
  have e := congrArg (contract f) h
  rw [contract_tensor,hf,one_pow,one_smul,map_zero] at e
  exact hx e

theorem scalar_of_form {x y : V} (h : tensor K x = tensor K y) (f : Dual K V)
    (hy : f y = 1) : (f x)^4 = 1 ∧ x = f x • y := by
  have e := contract_eq h f
  rw [hy,one_pow,one_smul] at e
  have hm := congrArg f e
  rw [map_smul,smul_eq_mul,← pow_succ,hy] at hm
  refine ⟨hm,?_⟩
  calc
    x = (f x)^4 • x := by rw [hm,one_smul]
    _ = f x • y := by rw [pow_succ',mul_smul,e]

theorem tensor_eq_iff (x y : V) :
    tensor K x = tensor K y ↔ ∃ a : K, a^4 = 1 ∧ x = a • y := by
  constructor
  · intro h
    by_cases hy : y = 0
    · subst y
      rw [tensor_zero,tensor_eq_zero_iff] at h
      exact ⟨1,one_pow _,by rw [h,smul_zero]⟩
    obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hy
    exact ⟨f x,scalar_of_form h f hf⟩
  · rintro ⟨a,ha,rfl⟩
    rw [tensor_smul,ha,one_smul]

end GI.Vector.Affine.Frame.FourthPower
