module

public import GITheory.Position.Batches.Restriction
public import GITheory.Position.Algebra.Linear

@[expose] public section

/-!
# The batch stabilizer and its section modulo induced units

The stabilizer consists of batch elements admitting an ambient coefficient
correction. A choice of one correction per such element, normalized at the
identity, yields exactly the section required by algebraic separation.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U : Submodule F V)

def allowed : Subgroup H where
  carrier := {g | ∃ u, U.map (D.move g u).toLinearMap = U}
  one_mem' := ⟨1,by rw [D.move_id]; exact Submodule.map_id U⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨u,hu⟩ := hg
    obtain ⟨v,hv⟩ := hh
    obtain ⟨w,hw⟩ := D.move_mul g h u v
    exact ⟨w,by rw [← hw]; exact carry_mul hu hv⟩
  inv_mem' {g} hg := by
    obtain ⟨u,hu⟩ := hg
    obtain ⟨v,hv⟩ := D.move_inv g u
    exact ⟨v,by rw [← hv]; exact carry_inv hu⟩

def batchGroup : Subgroup H := M ⊓ D.allowed U

theorem batchGroup_iff (g : H) :
    g ∈ D.batchGroup M U ↔ g ∈ M ∧ ∃ u, U.map (D.move g u).toLinearMap = U := Iff.rfl

structure Corrections where
  coeff : D.batchGroup M U → Cˣ
  identity : coeff 1 = 1
  carries : ∀ g, U.map (D.move g.val (coeff g)).toLinearMap = U

theorem corrections_exist : Nonempty (D.Corrections M U) := by
  classical
  have h (g : D.batchGroup M U) : ∃ u, U.map (D.move g.val u).toLinearMap = U :=
    g.property.2
  refine ⟨⟨fun g => if g = 1 then 1 else (h g).choose, by simp,?_⟩⟩
  intro g
  split
  · subst g
    rw [Subgroup.coe_one,D.move_id]
    exact Submodule.map_id U
  · exact (h g).choose_spec

namespace Corrections

variable {D M U} (E : D.Corrections M U)

def lift (g : D.batchGroup M U) : (RowEnd F U)ˣ := restrictTo (E.carries g)

theorem lift_apply (g : D.batchGroup M U) (x : U) :
    ((E.lift g).val.unop x).val = D.move g.val (E.coeff g) x.val :=
  restrict_apply _ _

theorem lift_one : E.lift 1 = 1 :=
  restrict_one _ (by rw [E.identity,Subgroup.coe_one,D.move_id])

theorem lift_mul (g h : D.batchGroup M U) :
    ∃ a : (induced C U)ˣ, (E.lift g).val * (E.lift h).val =
      (E.lift (g*h)).val * ((a : induced C U) : RowEnd F U) := by
  obtain ⟨w,hw⟩ := D.move_mul g.val h.val (E.coeff g) (E.coeff h)
  have he : U.map (D.move (g*h).val w).toLinearMap = U := by
    rw [Subgroup.coe_mul,← hw]
    exact carry_mul (E.carries g) (E.carries h)
  obtain ⟨a,ha⟩ := D.restrict_diff_unit (E.carries (g*h)) he
  refine ⟨a,Eq.trans ?_ ha⟩
  apply row_ext
  intro x
  apply Subtype.ext
  rw [row_mul,lift_apply,lift_apply,restrict_apply,Subgroup.coe_mul,← hw,LinearEquiv.trans_apply]

def unitSection : UnitSection (D.batchGroup M U) (RowEnd F U) where
  B := (induced C U).toSubring
  s := E.lift
  unital := E.lift_one
  normalizes g b := D.restrict_normalizes (E.carries g) b.val b.property
  defect := E.lift_mul

def testAlgebra (L : Subgroup (D.batchGroup M U)) : Subalgebra F (RowEnd F U) :=
  E.unitSection.algebra (F := F) (induced C U).algebraMap_mem L

theorem testAlgebra_eq (L : Subgroup (D.batchGroup M U)) :
    (E.testAlgebra L).toSubmodule = Submodule.span F
      {x | ∃ g ∈ L, ∃ a ∈ induced C U, x = (E.lift g).val * a} := by
  refine Eq.trans (E.unitSection.span_linear (F := F) (induced C U).algebraMap_mem L) ?_
  apply congrArg (Submodule.span F)
  ext x
  constructor
  · rintro ⟨g,hg,a,h⟩
    exact ⟨g,hg,a.val,a.property,h⟩
  · rintro ⟨g,hg,a,ha,h⟩
    exact ⟨g,hg,⟨a,ha⟩,h⟩

theorem induced_le (L : Subgroup (D.batchGroup M U)) : induced C U ≤ E.testAlgebra L :=
  fun a ha => E.unitSection.coeff_mem L ⟨a,ha⟩

theorem lift_mem {L : Subgroup (D.batchGroup M U)} {g : D.batchGroup M U} (hg : g ∈ L) :
    (E.lift g).val ∈ E.testAlgebra L := by
  have h := E.unitSection.term hg 1
  rw [Subring.coe_one,mul_one] at h
  exact h

end Corrections

end GI.Position.Batches.Context
