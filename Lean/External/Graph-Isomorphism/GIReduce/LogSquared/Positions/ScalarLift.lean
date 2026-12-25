module

public import GIReduce.LogSquared.Positions.ChartTransversal
public import GIReduce.Position.Batches.Generated

@[expose] public section

/-!
# The regular action of the corrected lifts is projective over the ground field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.FiniteAlgebra Module MulOpposite

namespace Scalar
attribute [local instance] Atlas.rightModule Atlas.rightTower

variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    {D : Context F H V F} {M : Subgroup H} {U : Submodule F V}
    (E : D.Corrections M U)

def right (g : D.batchGroup M U) : RowEnd F U ≃ₗ[F] RowEnd F U where
  toFun x := x * (E.lift g).val
  map_add' _ _ := add_mul _ _ _
  map_smul' a x := smul_mul_assoc a x _
  invFun x := x * (↑(E.lift g)⁻¹ : RowEnd F U)
  left_inv x := by simp only [mul_assoc,Units.mul_inv,mul_one]
  right_inv x := by simp only [mul_assoc,Units.inv_mul,mul_one]

theorem scale {a : RowEnd F U} {d : F} (ha : ∀ x : U, (a.unop x).val = op d • x.val)
    (v : RowEnd F U) : v * a = d • v := by
  apply row_ext
  intro x
  exact Subtype.ext (ha (v.unop x))

theorem defect (g h : D.batchGroup M U) :
    ∃ c : Fˣ, ∀ v, right E (g*h) v = (c : F) • right E h (right E g v) := by
  obtain ⟨a,ha⟩ := E.lift_mul g h
  obtain ⟨d,hd⟩ := induced_unit F U a
  refine ⟨d⁻¹,fun v => ?_⟩
  change v * (E.lift (g*h)).val = (↑d⁻¹ : F) • (v * (E.lift g).val * (E.lift h).val)
  rw [mul_assoc,ha,← mul_assoc,scale hd,← mul_smul,Units.inv_mul,one_smul]

def regular : Context F (D.batchGroup M U) (RowEnd F U) F where
  action := { act := right E, act_mul := defect E }
  one v := by
    change v * (E.lift 1).val = v
    rw [E.lift_one,Units.val_one,mul_one]
  commutes g v d := map_smul (right E g) d v

end Scalar

end Mixed
end GI.LogSquared.Positions
end

