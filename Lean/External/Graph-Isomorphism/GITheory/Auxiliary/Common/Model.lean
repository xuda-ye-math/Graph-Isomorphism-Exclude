module

public import GITheory.Auxiliary.Common.Opposite
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite

@[expose] public section

/-!
# A symmetric presentation of the common algebra

Both coordinate maps are surjective. Interchanging the two physical
algebras replaces the common algebra by its opposite, so all later
one-sided tests apply to either group without changing the vector
space or the original action.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Regular (F V M : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] where
  D : Subalgebra F (RowEnd F V)
  E : Subalgebra F (RowEnd F V)
  right : D →ₐ[F] M
  left : E →ₐ[F] Mᵐᵒᵖ
  onto : Function.Surjective right
  ontoOp : Function.Surjective left
  read : M →ₗ[F] V
  faithful : Function.Injective read
  mul_right : ∀ p a, read (p * right a) = a.val.unop (read p)
  mul_left : ∀ e p, read ((left e).unop * p) = e.val.unop (read p)

def Data.model (C : Data F V) (s : C.Section) : Regular F V C.M :=
  ⟨C.D,C.E,C.right,s.left,C.onto,s.onto,C.read,C.faithful,C.right_mul,s.act⟩

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)

def x := R.read 1

def flip : Regular F V Mᵐᵒᵖ where
  D := R.E
  E := R.D
  right := R.left
  left := (AlgEquiv.opOp F M).toAlgHom.comp R.right
  onto := R.ontoOp
  ontoOp := (AlgEquiv.opOp F M).surjective.comp R.onto
  read := R.read.comp (opLinearEquiv F).symm.toLinearMap
  faithful := R.faithful.comp unop_injective
  mul_right p a := R.mul_left a p.unop
  mul_left e p := R.mul_right p.unop e

theorem at_x (a : R.D) : R.read (R.right a) = a.val.unop R.x := by
  simpa only [one_mul,x] using R.mul_right 1 a

theorem range_D : R.read.range = space R.D R.x := by
  ext z
  rw [LinearMap.mem_range,Projection.mem]
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨a,rfl⟩ := R.onto p
    exact ⟨_,a.property,(R.at_x a).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,R.at_x ⟨a,ha⟩⟩

theorem flip_range : R.flip.read.range = R.read.range := by
  ext z
  exact ⟨fun ⟨p,hp⟩ => ⟨p.unop,hp⟩,fun ⟨q,hq⟩ => ⟨op q,hq⟩⟩

theorem range_E : R.read.range = space R.E R.x := R.flip_range.symm.trans R.flip.range_D

end Regular

end GI.Auxiliary.Common
