module

public import GITheory.Auxiliary.SingleExponential.Linearization.Matrices
public import GIReduce.Auxiliary.Common.Preimage
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

/-!
# Ordered coordinates on the faithful space of forms

Take the kernel of the right-linearity equations on all linear
maps from the augmented space into the residue algebra. The row
endomorphisms of this kernel use its computed basis on both sides.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Linearization

open GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common
open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

def productBasis {V : Type*} [AddCommGroup V] [Module F V] {m n : ℕ}
    (b : Basis (Fin m) F U) (c : Basis (Fin n) F V) : Basis (Fin (m+n)) F (U × V) :=
  (b.prod c).reindex finSumFinEquiv

namespace Augmented

variable (A : Augmented C U)

def postMap : C →ₗ[F] End F U :=
  A.right.toLinearMap.comp (opLinearEquiv F).toLinearMap

def difference (f : U →ₗ[F] W) : C →ₗ[F] (U →ₗ[F] W) where
  toFun c := f.comp (A.postMap c) - (LinearMap.mulRight F c.val).comp f
  map_add' c d := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_add,LinearMap.add_apply,
      LinearMap.mulRight_apply,Subalgebra.coe_add,mul_add]
    abel
  map_smul' t c := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_smul,LinearMap.smul_apply,
      LinearMap.mulRight_apply,Subalgebra.coe_smul,mul_smul_comm,smul_sub,RingHom.id_apply]

theorem difference_apply (f : U →ₗ[F] W) (c : C) (x : U) :
    A.difference f c x = f (A.post c x) - f x * c.val := rfl

def equations : (U →ₗ[F] W) →ₗ[F] (C →ₗ[F] (U →ₗ[F] W)) where
  toFun := A.difference
  map_add' f g := by
    ext c x
    simp only [difference_apply,LinearMap.add_apply,add_mul]
    abel
  map_smul' t f := by
    ext c x
    simp only [difference_apply,LinearMap.smul_apply,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem kernel : A.equations.ker = A.forms := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro h c x
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun h c) x)
  intro h
  ext c x
  exact sub_eq_zero.mpr (h c x)

variable [DecidableEq F] {n m l : ℕ} (u : Basis (Fin n) F U) (c : Basis (Fin m) F C)
    (w : Basis (Fin l) F W)

abbrev maps := (u.linearMap w).reindex finProdFinEquiv
abbrev system := (c.linearMap (maps u w)).reindex finProdFinEquiv

def formRows := Fiber.rows (V := U →ₗ[F] W) (W := C →ₗ[F] U →ₗ[F] W)
  (Coordinates.fromBasis (maps u w))
  (Coordinates.fromBasis (system u c w)) A.equations []

theorem form_span : rowSpan F (A.formRows u c w) = A.forms := by
  rw [formRows,Fiber.span,show rowSpan F ([] : List (C →ₗ[F] (U →ₗ[F] W))) = ⊥ by simp [rowSpan]]
  exact A.kernel

def formBasis : IndexedBasis F A.forms :=
  explicitBasis (maps u w) A.forms _ (A.form_span u c w)

theorem formBasis_bound : (A.formBasis u c w).1 ≤ l*n :=
  explicitBasis_length _ _ _ _

def matrixBasis : IndexedBasis F A.ambient :=
  let b := A.formBasis u c w
  ⟨b.1*b.1,rowEndBasis b.2⟩

theorem matrixBasis_size : (A.matrixBasis u c w).1 ≤ (l*n)^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul (A.formBasis_bound u c w) (A.formBasis_bound u c w)

end Augmented

end GI.Auxiliary.SingleExponential.Linearization
