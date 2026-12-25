module

public import GITheory.Auxiliary.Common.Model

@[expose] public section

/-!
# The full physical preimage of a history algebra

The second algebra on the original space realizes every left
multiplication by a history element. The same assertion holds for
units, using the finite-dimensional unit lifting theorem.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

section Units

variable {M : Type*} [Monoid M]

def turn (z : Mˣ) : Mᵐᵒᵖˣ := Units.opEquiv.symm (op z)

def back (z : Mᵐᵒᵖˣ) : Mˣ := (Units.opEquiv z).unop

theorem turn_val (z : Mˣ) : (turn z).val = op z.val := rfl
theorem back_val (z : Mᵐᵒᵖˣ) : (back z).val = z.val.unop := rfl
theorem turn_mul (z w : Mˣ) : turn (z*w) = turn w * turn z := Units.ext rfl
theorem back_mul (z w : Mᵐᵒᵖˣ) : back (z*w) = back w * back z := Units.ext rfl
@[simp] theorem turn_back (z : Mᵐᵒᵖˣ) : turn (back z) = z := Units.ext rfl
@[simp] theorem back_turn (z : Mˣ) : back (turn z) = z := Units.ext rfl

end Units

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable (C : Subalgebra F M)

def pull : Subalgebra F (RowEnd F V) := (C.op.comap R.left).map R.E.val

theorem pull_le : R.pull C ≤ R.E := by
  rintro _ ⟨e,_,rfl⟩
  exact e.property

theorem pull_iff (e : R.E) : e.val ∈ R.pull C ↔ (R.left e).unop ∈ C := by
  constructor
  · rintro ⟨a,ha,he⟩
    have h : a = e := Subtype.ext he
    subst a
    exact ha
  · exact fun h => ⟨e,h,rfl⟩

def translate (t : (R.pull C)ˣ) : Mˣ :=
  back (Units.map (R.left.comp (Subalgebra.inclusion (R.pull_le C))).toMonoidHom t)

theorem translate_mem (t : (R.pull C)ˣ) : (R.translate C t).val ∈ C :=
  (R.pull_iff C ⟨_,R.pull_le C t.val.property⟩).mp t.val.property

theorem translate_act (t : (R.pull C)ˣ) (p : M) :
    push (R.read p) (extend t) = R.read ((R.translate C t).val*p) :=
  (R.mul_left ⟨_,R.pull_le C t.val.property⟩ p).symm

theorem translate_onto [Module.Finite F R.E] [Finite (RowEnd F V)]
    (v : Mˣ) (hv : v.val ∈ C) : ∃ t, R.translate C t = v := by
  obtain ⟨e,he⟩ := units_surjective F R.left.toRingHom R.ontoOp (turn v)
  have h : (R.left e.val).unop = v.val := congrArg unop he
  have hm := (R.pull_iff C e.val).mpr (by rw [h]; exact hv)
  exact ⟨restrictUnit _ (extend e) hm,Units.ext h⟩

end Regular

end GI.Auxiliary.Common
