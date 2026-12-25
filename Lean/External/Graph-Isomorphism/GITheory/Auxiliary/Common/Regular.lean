module

public import GITheory.Auxiliary.Projection.Stable

@[expose] public section

/-!
# The regular algebra on a common cyclic space

Use the image of the right operators on the common space as the
algebra. Evaluation at the source is a bijective linear map to the
space, including when the original operator action has a kernel.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Data (F V : Type*) [Field F] [AddCommGroup V] [Module F V] where
  x : V
  D : Subalgebra F (RowEnd F V)
  E : Subalgebra F (RowEnd F V)
  equal : space D x = space E x
  comm : Cross (F := F) (V := V) D E

namespace Data

variable (C : Data F V)

abbrev U := space C.D C.x

def unitVector : C.U := ⟨C.x,gen _ _⟩

def operators : C.D →ₐ[F] RowEnd F C.U where
  toFun a := op (a.val.unop.restrict (p := C.U) (q := C.U)
    (fun _ hy => space_preserved hy a.property))
  map_zero' := row_ext fun _ => Subtype.ext rfl
  map_one' := row_ext fun _ => Subtype.ext rfl
  map_add' _ _ := row_ext fun _ => Subtype.ext rfl
  map_mul' _ _ := row_ext fun _ => Subtype.ext rfl
  commutes' t := row_ext fun z => Subtype.ext (by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    rfl)

abbrev M := C.operators.range

def right : C.D →ₐ[F] C.M := C.operators.rangeRestrict

theorem onto : Function.Surjective C.right := by
  rintro ⟨z,a,ha⟩
  exact ⟨a,Subtype.ext ha⟩

def read : C.M →ₗ[F] V where
  toFun a := (a.val.unop C.unitVector).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem one : C.read 1 = C.x := rfl

theorem eval (a : C.D) : C.read (C.right a) = a.val.unop C.x := rfl

theorem right_mul (p : C.M) (a : C.D) :
    C.read (p * C.right a) = a.val.unop (C.read p) := rfl

theorem faithful : Function.Injective C.read := by
  intro p q
  obtain ⟨a,rfl⟩ := C.onto p
  obtain ⟨b,rfl⟩ := C.onto q
  intro he
  apply Subtype.ext
  apply row_ext
  intro v
  apply Subtype.ext
  change a.val.unop v.val = b.val.unop v.val
  obtain ⟨e,het,hv⟩ := Projection.mem.mp (C.equal.le v.property)
  rw [← hv,← row_mul,← row_mul,C.comm.symm _ het _ a.property,C.comm.symm _ het _ b.property,
    row_mul,row_mul,← C.eval,← C.eval,he]

theorem read_range : C.read.range = C.U := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact (a.val.unop C.unitVector).property
  · intro h
    obtain ⟨a,ha,rfl⟩ := Projection.mem.mp h
    exact ⟨C.right ⟨a,ha⟩,rfl⟩

end Data

end GI.Auxiliary.Common
