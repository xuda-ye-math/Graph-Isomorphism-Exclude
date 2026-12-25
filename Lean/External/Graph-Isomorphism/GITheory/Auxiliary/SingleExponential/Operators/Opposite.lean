module

public import GITheory.Auxiliary.SingleExponential.Operators.Projection
public import GITheory.Auxiliary.Common.Preimage

@[expose] public section

/-!
# Reversing the two coefficient actions

An ordinary unit acts on the left through its inverse. Passing to
the opposite ring makes this a right action. Reversing a comparison
test also reverses the complete algebra of singular coefficients.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Common GI.Auxiliary.Projection

namespace Coefficients

variable (B)

def flip : Coefficients K G Cᵐᵒᵖ where
  σ := B.σ
  γ := {
    toFun g := (B.γ g).op
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by rw [map_mul]; rfl }
  scalar g r := congrArg op (B.scalar g r)
  entrywise g h := congrArg RingEquiv.op (B.entrywise g h)

theorem flip_product (g : G) (s t : Cˣ) :
    B.flip.product g (turn s⁻¹) (turn t⁻¹) = turn (B.product g s t)⁻¹ := by
  rw [product,product,mul_inv_rev,turn_mul,← map_inv]
  rfl

theorem flip_inverse (g : G) (s : Cˣ) :
    B.flip.inverse g (turn s⁻¹) = turn (B.inverse g s)⁻¹ := by
  rw [inverse,inverse,← map_inv,inv_inv]
  rfl

theorem flip_carry (g : G) (s : Cˣ) (a : C) :
    B.flip.carry g (turn s⁻¹) (op a) = op (B.carry g s a) := by
  change op (B.γ g⁻¹ ((s⁻¹).val * (a * s.val))) = _
  rw [← mul_assoc]
  rfl

end Coefficients

namespace Anchor

def flip : Anchor B.flip V where
  ρ := P.ρ
  post := P.pre
  pre := P.post.comp (AlgEquiv.opOp K C).symm.toAlgHom
  cross a b := (P.cross b.unop.unop a).symm
  move_post g a x := P.move_pre g a.unop x
  move_pre g a x := P.move_post g a.unop x
  read := (opLinearEquiv K).toLinearMap.comp P.read
  read_post a x := congrArg op (P.read_pre a.unop x)
  read_pre a x := congrArg op (P.read_post a.unop x)
  read_act g x := congrArg op (P.read_act g x)

theorem flip_move (g : G) (s : Cˣ) (x : V) :
    P.flip.move g (turn s⁻¹) x = P.move g s x :=
  congrArg (P.ρ.act g) (P.commute x s.val (s⁻¹).val).symm

end Anchor

namespace Question

variable {P} (T : Question P.flip) [Finite C]

def reverse : Question P where
  test x y g s := T.test x y g (turn s⁻¹)
  D x := (T.D x).unop
  retain {x y g s} h := T.retain ((P.flip_move g s x).trans h)
  singular x a h := T.singular x (show op a ∈ P.flip.centralizer x from
    (show P.right x a = P.left x a from h).symm)
  at_one x s := by
    let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
    rw [T.at_one,Subalgebra.mem_unop]
    change ((turn s)⁻¹).val ∈ T.D x ↔ (turn s).val ∈ T.D x
    exact ⟨fun h => inv_inv (turn s) ▸ inverse_mem _ h,inverse_mem _⟩
  times {x y z g h s t} a b := by
    rw [← B.flip_product]
    exact T.times a b
  inverse {x y g s} h := by rw [← B.flip_inverse]; exact T.inverse h
  normal {x y g s} h a := by
    rw [Subalgebra.mem_unop,Subalgebra.mem_unop,← B.flip_carry]
    exact T.normal h _

end Question

end GI.Auxiliary.SingleExponential.Operators
