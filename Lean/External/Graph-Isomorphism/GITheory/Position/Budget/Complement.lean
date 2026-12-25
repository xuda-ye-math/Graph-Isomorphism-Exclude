module

public import GITheory.Position.Batches.Recursive
public import GITheory.Position.Budget.Compatible

@[expose] public section

/-!
# The complementary action in row coordinates

Projective factors are scalar units in every test algebra. Any operator
in a test algebra commutes with the complementary action on the span.
-/

namespace GI.Position.Batches.Context

open BudgetTest Module

universe u v

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V} {x : U}
  (hu : U = D.orbitSpan Y x.val)

def complement (v : Y) := rowUnit ((D.restriction hu).act v)

theorem complement_apply (v : Y) (z : U) :
    ((complement hu v).val.unop z).val = D.action.act v.val z.val :=
  D.restriction_apply hu v z

theorem complement_one : complement hu 1 = 1 := by
  apply Units.ext
  apply row_ext
  intro z
  apply Subtype.ext
  rw [complement_apply,Subgroup.coe_one,D.one,Units.val_one,row_one]

theorem complement_mul (v w : Y) (R : Subalgebra F (RowEnd F U)) :
    ∃ u : Rˣ, complement hu v * complement hu w = complement hu (v*w) * forgetUnit u := by
  obtain ⟨c,hc⟩ := (D.restriction hu).act_mul v w
  let u := Units.map (algebraMap F R).toMonoidHom c⁻¹
  refine ⟨u,Units.ext (row_ext fun z => ?_)⟩
  rw [Units.val_mul,Units.val_mul,row_mul,row_mul]
  change (D.restriction hu).act w ((D.restriction hu).act v z) =
    (algebraMap F (RowEnd F U) (↑c⁻¹ : F)).unop ((D.restriction hu).act (v*w) z)
  rw [hc,Algebra.algebraMap_eq_smul_one]
  change _ = (↑c⁻¹ : F) • ((c : F) • ((D.restriction hu).act w ((D.restriction hu).act v z)))
  rw [← mul_smul, Units.inv_mul,one_smul]

theorem complement_commutes (v : Y) {a : (RowEnd F U)ˣ} (ha : a.val ∈ D.central Y U) :
    a * complement hu v = complement hu v * a := by
  apply Units.ext
  apply row_ext
  intro z
  apply Subtype.ext
  rw [Units.val_mul,Units.val_mul,row_mul,row_mul,complement_apply]
  exact ha v.val v.property _ _ (complement_apply hu v z).symm

end GI.Position.Batches.Context
