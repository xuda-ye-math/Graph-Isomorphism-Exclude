module

public import GITheory.Auxiliary.Radical.Detection
public import GITheory.Auxiliary.SingleExponential.Components.Fixed

@[expose] public section

/-!
# A small faithful space for a layer

Use right-linear forms with values in the residue ring. The projection
onto the coefficient algebra puts a copy of that ring inside this very
space. Evaluating a form at a vector and returning to this copy makes
the vector into a square matrix without adding any extra coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

structure Augmented (C : Subalgebra F W) (U : Type*) [AddCommGroup U] [Module F U]
    extends Actions F C C U where
  proj : U →ₗ[F] C
  point : U
  at_point : proj point = 1
  proj_left : ∀ c x, proj (left c x) = c * proj x
  proj_right : ∀ c x, proj (right (op c) x) = proj x * c

namespace Augmented

variable (A : Augmented C U)

abbrev post (c : C) := A.toActions.post c

def forms : Submodule F (U →ₗ[F] W) where
  carrier := {f | ∀ c : C, ∀ x, f (A.post c x) = f x * c.val}
  zero_mem' := by intro c x; simp
  add_mem' := by
    intro f g hf hg c x
    rw [LinearMap.add_apply,LinearMap.add_apply,hf c x,hg c x,add_mul]
  smul_mem' := by
    intro a f hf c x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hf c x,smul_mul_assoc]

theorem form (h : A.forms) (c : C) (x : U) :
    h.val (A.post c x) = h.val x * c.val := h.property c x

def copy : W →ₗ[F] A.forms where
  toFun x := ⟨(LinearMap.mulLeft F x).comp (C.val.toLinearMap.comp A.proj),by
    intro c v
    change x * (A.proj (A.right (op c) v)).val = x * (A.proj v).val * c.val
    rw [A.proj_right,Subalgebra.coe_mul,mul_assoc]⟩
  map_add' x y := Subtype.ext (LinearMap.ext fun v =>
    show (x+y) * (A.proj v).val = _ from add_mul _ _ _)
  map_smul' a x := Subtype.ext (LinearMap.ext fun v =>
    show (a • x) * (A.proj v).val = _ from smul_mul_assoc _ _ _)

theorem copy_apply (x : W) (v : U) : (A.copy x).val v = x * (A.proj v).val := rfl

theorem read_copy (x : W) : (A.copy x).val A.point = x := by
  rw [copy_apply,at_point,Subalgebra.coe_one,mul_one]

theorem copy_injective : Function.Injective A.copy :=
  Function.LeftInverse.injective (g := fun h : A.forms => h.val A.point) A.read_copy

def regular : (↥C)ᵐᵒᵖ →ₐ[F] End F W :=
  (show Wᵐᵒᵖ →ₐ[F] End F W from Algebra.lsmul F F W).comp C.val.op

theorem regular_injective : Function.Injective (regular (C := C)) := by
  intro x y e
  have h : (1 : W) * x.unop.val = 1 * y.unop.val := LinearMap.congr_fun e 1
  rw [one_mul,one_mul] at h
  exact unop_injective (Subtype.ext h)

theorem detect [IsSemisimpleRing C] {x : U} (hx : x ≠ 0) :
    ∃ h : A.forms, h.val x ≠ 0 := by
  obtain ⟨f,hf,hr⟩ := A.toActions.last regular regular_injective hx
  exact ⟨⟨f,hr⟩,hf⟩

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
