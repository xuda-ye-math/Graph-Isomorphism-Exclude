module

public import GITheory.Auxiliary.SingleExponential.Components.Multipliers

@[expose] public section

/-!
# Exactness of the prescribed-label test

Pull the destination back by a permitted pair. The remaining question
has identity label. Its commuting regular actions return one unit on
each side, with the left factor acting by the inverse correction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Multipliers

open GI.Auxiliary.Projection GI.Auxiliary.Residue GI.Position.Batches MulOpposite Module

variable {F W : Type*} [Field F] [Ring W] [Algebra F W]
    (A B : Subalgebra F W)
variable [Finite W]

def coefficient (x : Wˣ) (hx : x.val ∈ A) : Aˣ where
  val := ⟨x.val,hx⟩
  inv := ⟨(x⁻¹).val,inverse_mem A hx⟩
  val_inv := Subtype.ext x.val_inv
  inv_val := Subtype.ext x.inv_val

def putRight (x : Wˣ) (hx : x.val ∈ A) : (right A)ˣ :=
  Units.map (post A).rangeRestrict.toMonoidHom (coefficient A x hx)

def putLeft (x : Wˣ) (hx : x.val ∈ B) : (left B)ˣ :=
  let a := coefficient B x hx
  Units.map (pre B).rangeRestrict.toMonoidHom
    (⟨op a.val,op a.inv,congrArg op a.inv_val,congrArg op a.val_inv⟩ : Bᵐᵒᵖˣ)

theorem right_value (x : Wˣ) (hx : x.val ∈ A) : rightValue A (putRight A x hx) = x :=
  Units.ext (one_mul x.val)

theorem left_value (x : Wˣ) (hx : x.val ∈ B) : leftValue B (putLeft B x hx) = x :=
  Units.ext (mul_one x.val)

variable {G : Type*} [Group G] {P R : Family F G W} {x y : W}
    {u : (right P.coeff)ˣ} {v : (left R.coeff)ˣ}

theorem pass (h : push (push x ((side P.coeff).matrix (1,u))) (extend v) = y) :
    Pass P R x y 1 (rightValue P.coeff u) (leftValue R.coeff v)⁻¹ := by
  refine ⟨(P.one_iff _).mpr (post_mem _ u),
    (R.one_iff _).mpr (inverse_mem _ (pre_mem _ v)),?_⟩
  rw [← h,acted,Units.inv_mul_cancel_left]

theorem test (P R : Family F G W) (x y : W) :
    1 ∈ (side P.coeff).question (left R.coeff) x y ↔ 1 ∈ solutions P R x y := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,pass h⟩
  rintro ⟨a,b,h⟩
  have ha := (P.one_iff a).mp h.right
  have hb := inverse_mem R.coeff ((R.one_iff b).mp h.left)
  refine ⟨putRight _ a ha,putLeft _ b⁻¹ hb,?_⟩
  erw [acted,right_value,left_value,h.eq,Units.inv_mul_cancel_left]

theorem translated {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) :
    1 ∈ (side P.coeff).question (left R.coeff) x (r.val * y * (p⁻¹).val) ↔
      g ∈ solutions P R x y := by
  rw [test,← tail_iff hp hr,one_mul]

theorem witness {g : G} {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r)
    (h : push (push x ((side P.coeff).matrix (1,u))) (extend v) =
      r.val * y * (p⁻¹).val) :
    Pass P R x y g (rightValue P.coeff u * p) ((leftValue R.coeff v)⁻¹ * r) := by
  have t : Pass P R (r.val * y * (p⁻¹).val) y g p r :=
    ⟨hp,hr,by rw [mul_assoc,Units.inv_mul,mul_one]⟩
  simpa only [one_mul] using (pass (P := P) (R := R) h).mul t

end GI.Auxiliary.SingleExponential.Components.Multipliers
