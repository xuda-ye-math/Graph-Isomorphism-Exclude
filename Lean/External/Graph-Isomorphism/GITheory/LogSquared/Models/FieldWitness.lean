module

public import GITheory.LogSquared.Models.FieldTest

@[expose] public section

/-!
# Completeness of the companion-column search
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open Module

namespace PowerCode

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

theorem valid_basis {E : Type} [Field E] [Algebra (ZMod p) E]
    (b : Basis (Fin a) (ZMod p) E) (z : E) (hb : ∀ i, b i = z^i.val) :
    Valid (b.equivFun (z^a)) := by
  have h₁ : b.equivFun.symm (unitVector 0) = 1 := by
    rw [coord_unit,hb,Fin.val_zero,pow_zero]
  constructor
  · intro x y w
    apply b.equivFun.symm.injective
    simp only [coord_product b z hb,mul_assoc]
  · intro x y
    apply b.equivFun.symm.injective
    rw [coord_product b z hb,coord_product b z hb,mul_comm]
  · intro x
    apply b.equivFun.symm.injective
    rw [coord_product b z hb,h₁,one_mul]
  · intro x y w
    apply b.equivFun.symm.injective
    simp only [coord_product b z hb,map_add,mul_add]
  · intro x hx
    refine ⟨b.equivFun (b.equivFun.symm x)⁻¹, b.equivFun.symm.injective ?_⟩
    have he : b.equivFun.symm x ≠ 0 :=
      fun h => hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    rw [coord_product b z hb,LinearEquiv.symm_apply_apply,h₁,mul_inv_cancel₀ he]

theorem valid_exists (p a : ℕ) [Fact p.Prime] [NeZero a] :
    ∃ c : Word p a, Valid c := by
  let E := FiniteField.Extension (ZMod p) p a
  let b := GI.FiniteAlgebra.fieldBasis (ZMod p) E
  have he : b.dim = a := by
    rw [← b.finrank,FiniteField.finrank_zmod_extension,Module.finrank_self,one_mul]
  let e := finCongr he
  refine ⟨_,valid_basis (b.basis.reindex e) b.gen ?_⟩
  intro i
  rw [Basis.reindex_apply,b.basis_eq_pow]
  rfl

end PowerCode

end GI.LogSquared.Models

