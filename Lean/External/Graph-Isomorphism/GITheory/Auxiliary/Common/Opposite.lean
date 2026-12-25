module

public import GITheory.Auxiliary.Common.Regular

@[expose] public section

/-!
# The second action is left multiplication

A section only needs to solve the linear equation at the source.
Its images in the common algebra are unique and the second
permutation action has the reversed multiplication order.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Data

variable (C : Data F V)

structure Section where
  lift : C.E → C.D
  agrees : ∀ e, (lift e).val.unop C.x = e.val.unop C.x

namespace Section

variable {C} (s : C.Section)

def value (e : C.E) := C.right (s.lift e)

theorem image (e : C.E) : C.read (s.value e) = e.val.unop C.x := s.agrees e

theorem act (e : C.E) (p : C.M) : C.read (s.value e*p) = e.val.unop (C.read p) := by
  obtain ⟨a,rfl⟩ := C.onto p
  rw [C.right_mul,s.image,C.eval,← row_mul,C.comm.symm _ e.property _ a.property,row_mul]

theorem unique (t : C.Section) (e : C.E) : s.value e = t.value e :=
  C.faithful ((s.image e).trans (t.image e).symm)

theorem surjective : Function.Surjective s.value := by
  intro p
  have hp : C.read p ∈ space C.E C.x :=
    C.equal.le (C.read_range.le ⟨p,rfl⟩)
  obtain ⟨e,he,he'⟩ := Projection.mem.mp hp
  exact ⟨⟨e,he⟩,C.faithful ((s.image _).trans he')⟩

theorem reverse (e f : C.E) : s.value (e*f) = s.value f * s.value e := by
  apply C.faithful
  rw [s.act,s.image,s.image]
  rfl

def left : C.E →ₐ[F] C.Mᵐᵒᵖ where
  toFun e := op (s.value e)
  map_one' := congrArg op (C.faithful ((s.image 1).trans C.one.symm))
  map_zero' := congrArg op (C.faithful (by rw [s.image,map_zero]; rfl))
  map_mul' e f := congrArg op (s.reverse e f)
  map_add' e f := congrArg op (C.faithful (by rw [s.image,map_add,unop_op,unop_op,s.image,s.image]; rfl))
  commutes' t := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,← op_one,← op_smul]
    apply congrArg op
    apply C.faithful
    rw [s.image,map_smul,C.one]
    rfl

theorem onto : Function.Surjective s.left := by
  intro q
  obtain ⟨e,he⟩ := s.surjective q.unop
  exact ⟨e,congrArg op he⟩

theorem equation (a : C.D) (e : C.E) :
    C.read ((s.left e).unop * C.right a) = e.val.unop (a.val.unop C.x) :=
  s.act e (C.right a)

end Section
end Data

end GI.Auxiliary.Common
