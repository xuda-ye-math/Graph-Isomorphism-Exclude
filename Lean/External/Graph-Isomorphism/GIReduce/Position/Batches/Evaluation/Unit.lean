module

public import GIReduce.Position.Batches.Evaluation.Action

@[expose] public section

/-!
# Invertible changes of values and their kernels

A correction is obtained by restricting the genuine ambient action
to the base field, then applying a nonzero scalar of the large field.
Both maps act on all outputs, including zero.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open GI.FiniteAlgebra Module MulOpposite

section

variable {k R U : Type*} [Field k] [AddCommGroup R] [Module k R]
    [AddCommGroup U] [Module k U]

theorem unop_injective (a : (Coefficients k U)ˣ) : Function.Injective a.val.unop := by
  have h : (a⁻¹).val.unop * a.val.unop = 1 := congrArg unop a.val_inv
  have left : Function.LeftInverse (a⁻¹).val.unop a.val.unop := by
    intro x
    change ((a⁻¹).val.unop * a.val.unop) x = x
    rw [h]
    rfl
  exact left.injective

theorem kernel_post (a : (Coefficients k U)ˣ) (z : R →ₗ[k] U) :
    LinearMap.ker (op a.val • z) = LinearMap.ker z := by
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_ker,post_apply,
    ← map_zero a.val.unop,(unop_injective a).eq_iff,map_zero]

end

variable {k E G : Type*} [Field k] [Field E] [Algebra k E] [Group G]
    {U : Type*} [AddCommGroup U] [Module k U] [Module E U] [IsScalarTower k E U]
    (T : LinearRight E G U)

variable (k) in
def correction (g : G) (c : Eˣ) : End k U :=
  ((c : E) • T.act g).restrictScalars k

theorem correction_apply (g : G) (c : Eˣ) (x : U) :
    correction k T g c x = (c : E) • T.act g x := rfl

variable (k) in
theorem correction_inverse (g : G) (c : Eˣ) :
    correction k T g⁻¹ c⁻¹ * correction k T g c = 1 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,correction_apply,correction_apply,map_smul,← T.act_mul,
    mul_inv_cancel,T.act_one]
  exact inv_smul_smul c x

variable (k) in
def unit (g : G) (c : Eˣ) : (Coefficients k U)ˣ where
  val := op (correction k T g c)
  inv := op (correction k T g⁻¹ c⁻¹)
  val_inv := congrArg op (correction_inverse k T g c)
  inv_val := by
    have h := correction_inverse k T g⁻¹ c⁻¹
    rw [inv_inv,inv_inv] at h
    exact congrArg op h

theorem unit_apply {R : Type*} [AddCommGroup R] [Module k R]
    (g : G) (c : Eˣ) (z : R →ₗ[k] U) (b : R) :
    (op (unit k T g c).val • z) b = (c : E) • T.act g (z b) := rfl

end GI.Position.Batches.Evaluation

