module

public import GITheory.Algebra.Finite.Projective
public import GITheory.Position.Batches.Coefficients

@[expose] public section

/-!
# Projective lifts corrected by ambient units

A corrected map consists of the given lift followed by the action of a
coefficient unit. Products and inverses are again corrected maps. Scalar
discrepancies are absorbed by explicit units of the coefficient algebra.
-/

namespace GI.Position.Batches

open Module MulOpposite GI.FiniteAlgebra

structure Context (F H V C : Type*) [Field F] [Group H] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] where
  action : ProjectiveRight F H V
  one : ∀ x, action.act 1 x = x
  commutes : ∀ g x (c : C), action.act g (op c • x) = op c • action.act g x

namespace Context

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C)

def move (g : H) (u : Cˣ) : V ≃ₗ[F] V where
  toFun x := op u.val • D.action.act g x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by rw [map_smul,smul_comm]; rfl
  invFun y := (D.action.act g).symm (op (↑u⁻¹ : C) • y)
  left_inv x := by
    dsimp only
    rw [← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul, LinearEquiv.symm_apply_apply]
  right_inv y := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, ← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul]

theorem move_apply (g : H) (u : Cˣ) (x : V) :
    D.move g u x = op u.val • D.action.act g x := rfl

theorem move_one (u : Cˣ) (x : V) : D.move 1 u x = op u.val • x := by
  rw [move_apply,D.one]

theorem move_id : D.move 1 1 = LinearEquiv.refl F V := by
  ext x
  rw [move_one,Units.val_one,op_one,one_smul]
  rfl

theorem move_coeff (g : H) (u v : Cˣ) (x : V) :
    D.move g (u*v) x = op v.val • D.move g u x := by
  rw [move_apply,move_apply,Units.val_mul,op_mul,mul_smul]

theorem move_mul (g h : H) (u v : Cˣ) :
    ∃ w : Cˣ, (D.move g u).trans (D.move h v) = D.move (g*h) w := by
  obtain ⟨c,hc⟩ := D.action.act_mul g h
  let a := Units.map (algebraMap F C).toMonoidHom c⁻¹
  have ha (x : V) : op a.val • ((c : F) • x) = x := by
    change op (algebraMap F C (↑c⁻¹ : F)) • ((c : F) • x) = x
    rw [Algebra.algebraMap_eq_smul_one, op_smul, op_one, smul_assoc, one_smul, ← mul_smul,
      Units.inv_mul, one_smul]
  refine ⟨a*(u*v),?_⟩
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.trans_apply,move_coeff,move_apply,move_apply,move_apply,
    D.commutes,hc,ha,Units.val_mul,op_mul,mul_smul]

theorem move_inv (g : H) (u : Cˣ) :
    ∃ v : Cˣ, (D.move g u).symm = D.move g⁻¹ v := by
  obtain ⟨w,hw⟩ := D.move_mul g g⁻¹ u 1
  rw [mul_inv_cancel] at hw
  refine ⟨1*w⁻¹,?_⟩
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (D.move g u).surjective x
  rw [LinearEquiv.symm_apply_apply,move_coeff,← LinearEquiv.trans_apply,hw,
    move_one,← mul_smul,← op_mul,Units.mul_inv,op_one,one_smul]

theorem move_diff (g : H) (u v : Cˣ) (x : V) :
    D.move g v ((D.move g u).symm x) = op (u⁻¹*v).val • x := by
  obtain ⟨y,rfl⟩ := (D.move g u).surjective x
  rw [LinearEquiv.symm_apply_apply,← move_coeff,mul_inv_cancel_left]

theorem move_conj (g : H) (u : Cˣ) (c : C) (x : V) :
    D.move g u (op c • (D.move g u).symm x) = op ((↑u⁻¹ : C) * c * u.val) • x := by
  obtain ⟨y,rfl⟩ := (D.move g u).surjective x
  rw [LinearEquiv.symm_apply_apply,move_apply, D.commutes,move_apply,← mul_smul, ← op_mul,
    ← mul_smul,← op_mul,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

end Context
end GI.Position.Batches
