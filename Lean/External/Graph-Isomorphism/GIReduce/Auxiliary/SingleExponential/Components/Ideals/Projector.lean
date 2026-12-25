module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Projector
public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Conjugate
public import GIReduce.Position.Batches.Generated

@[expose] public section

/-!
# Projectors by linear equations on the ideal basis

The unknown belongs to the ideal itself. Its action on each basis
vector has to agree with the identity. Solving in the ideal rather
than in the entire ring prevents an unwanted complementary summand.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open Module

variable {F A B : Type*} [Field F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]

open GI.FiniteAlgebra GI.Position.Batches MulOpposite

variable (d : Hand) (I : Submodule F A) (h : stable d I)

def operator : I →ₗ[F] RowEnd F I where
  toFun x := op (((action F d x.val).comp I.subtype).codRestrict I
    (fun y => by cases d <;> exact h _ x.property y.val))
  map_add' x y := by
    apply unop_injective
    ext z
    cases d
    · exact add_mul x.val y.val z.val
    · exact mul_add z.val x.val y.val
  map_smul' c x := by
    apply unop_injective
    ext y
    cases d
    · exact smul_mul_assoc c x.val y.val
    · exact mul_smul_comm c y.val x.val

theorem apply_operator (x y : I) :
    ((operator d I h x).unop y).val = act d x.val y.val := by cases d <;> rfl

variable [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F I)

def projection : I :=
  ((Coordinates.fromBasis b).solve (Coordinates.fromBasis (rowEndBasis b)) (operator d I h) 1).getD 0

variable [Finite A] [IsSemisimpleRing A]

theorem solves : operator d I h (projection d I h b) = 1 := by
  obtain ⟨e,he,u⟩ := identity d I h
  refine (Coordinates.fromBasis b).solve_getD (Coordinates.fromBasis (rowEndBasis b))
    (operator d I h) 1 ?_
  refine ⟨⟨e,he⟩,?_⟩
  apply unop_injective
  ext x
  rw [apply_operator]
  exact u _ x.property

theorem projected {x : A} (hx : x ∈ I) : act d (projection d I h b).val x = x := by
  have e := apply_operator d I h (projection d I h b) ⟨x,hx⟩
  rw [solves] at e
  exact e.symm

theorem projection_idem : IsIdempotentElem (projection d I h b).val := by
  have e := projected d I h b (projection d I h b).property
  cases d <;> exact e

theorem projection_fixed : fixed F d (projection d I h b).val = I :=
  fixed_eq d I h (projection d I h b).property (fun _ hx => projected d I h b hx)

end GI.Auxiliary.SingleExponential.Components.Ideals
