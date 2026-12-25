module

public import GITheory.Auxiliary.SingleExponential.Components.System
public import GITheory.Auxiliary.Projection.Question
public import GITheory.Position.Batches.Coefficients

@[expose] public section

/-!
# The two regular actions for a prescribed movement

Right and left multiplication commute on the ambient algebra. Even
if the charged subspace has an annihilator, evaluating either regular
operator at the identity recovers its actual coefficient.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Multipliers

open GI.Auxiliary.Projection GI.Auxiliary.Residue GI.Position.Batches MulOpposite Module

variable {F W : Type*} [Field F] [Ring W] [Algebra F W]
    (A B : Subalgebra F W)

def post : A →ₐ[F] RowEnd F W where
  toFun a := op (LinearMap.mulRight F a.val)
  map_one' := row_ext mul_one
  map_mul' a b := row_ext fun x => (mul_assoc x a.val b.val).symm
  map_zero' := row_ext mul_zero
  map_add' a b := row_ext fun x => mul_add x a.val b.val
  commutes' a := row_ext fun x => by
    change x * algebraMap F W a = a • x
    rw [← Algebra.commutes,Algebra.smul_def]

def pre : Bᵐᵒᵖ →ₐ[F] RowEnd F W where
  toFun b := op (LinearMap.mulLeft F b.unop.val)
  map_one' := row_ext one_mul
  map_mul' a b := row_ext fun x => mul_assoc b.unop.val a.unop.val x
  map_zero' := row_ext zero_mul
  map_add' a b := row_ext fun x => add_mul a.unop.val b.unop.val x
  commutes' a := row_ext fun x => by
    change algebraMap F W a * x = a • x
    rw [Algebra.smul_def]

abbrev right := (post A).range
abbrev left := (pre B).range
abbrev side := GI.Auxiliary.Projection.Side.fixed (right A)

theorem commutes : Cross (side A).operators (left B) := by
  intro a ha b hb
  have hm : a ∈ right A := by
    rcases ha with ha | ⟨⟨g,u⟩,rfl⟩
    · exact ha
    · rw [show g = 1 from Subsingleton.elim _ _,(side A).correction]
      exact extend_mem u
  obtain ⟨r,rfl⟩ := hm
  obtain ⟨l,rfl⟩ := hb
  exact row_ext fun x => (mul_assoc l.unop.val x r.val).symm

theorem post_mem (u : (right A)ˣ) : u.val.val.unop 1 ∈ A := by
  obtain ⟨a,ha⟩ := u.val.property
  rw [← ha]
  change (1 : W) * a.val ∈ A
  rw [one_mul]
  exact a.property

theorem pre_mem (u : (left B)ˣ) : u.val.val.unop 1 ∈ B := by
  obtain ⟨a,ha⟩ := u.val.property
  rw [← ha]
  change a.unop.val * 1 ∈ B
  rw [mul_one]
  exact a.unop.property

theorem post_apply (u : (right A)ˣ) (x : W) :
    u.val.val.unop x = x * u.val.val.unop 1 := by
  obtain ⟨a,ha⟩ := u.val.property
  rw [← ha]
  change x * a.val = x * (1 * a.val)
  rw [one_mul]

theorem pre_apply (u : (left B)ˣ) (x : W) :
    u.val.val.unop x = u.val.val.unop 1 * x := by
  obtain ⟨a,ha⟩ := u.val.property
  rw [← ha]
  change a.unop.val * x = a.unop.val * 1 * x
  rw [mul_one]

theorem cancelAuxiliaryUnit {D : Subalgebra F (RowEnd F W)} (u : Dˣ) :
    u.val.val.unop ((u⁻¹).val.val.unop 1) = 1 :=
  congrArg (fun a : D => a.val.unop 1) u.inv_mul

def rightValue (u : (right A)ˣ) : Wˣ where
  val := u.val.val.unop 1
  inv := (u⁻¹).val.val.unop 1
  val_inv := by simpa only [inv_inv,← post_apply] using cancelAuxiliaryUnit u⁻¹
  inv_val := (post_apply _ u _).symm.trans (cancelAuxiliaryUnit u)

def leftValue (u : (left B)ˣ) : Wˣ where
  val := u.val.val.unop 1
  inv := (u⁻¹).val.val.unop 1
  val_inv := (pre_apply _ u _).symm.trans (cancelAuxiliaryUnit u)
  inv_val := by simpa only [inv_inv,← pre_apply] using cancelAuxiliaryUnit u⁻¹

theorem acted (x : W) (u : (right A)ˣ) (v : (left B)ˣ) :
    push (push x ((side A).matrix (1,u))) (extend v) =
      (leftValue B v).val * (x * (rightValue A u).val) := by
  erw [(side A).correction u]
  exact (pre_apply B v _).trans (congrArg ((leftValue B v).val * ·) (post_apply A u _))

end GI.Auxiliary.SingleExponential.Components.Multipliers
