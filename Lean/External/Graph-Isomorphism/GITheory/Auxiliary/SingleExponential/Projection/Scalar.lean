module

public import GITheory.Auxiliary.SingleExponential.Projection.Coefficients
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# Active factors of a projective action

Scalar labels form a subgroup. A perfect subgroup whose matrices
commute exactly has only scalar labels, since every commutator is
scalar. If all labels are scalar, a single specified test suffices.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite
open scoped commutatorElement

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F G V)

def Scalar (g : G) := ∃ c : Fˣ, ∀ x, ρ.act g x = (c : F) • x

theorem scalar_one : Scalar ρ 1 := by
  obtain ⟨c,hc⟩ := ρ.act_mul 1 1
  rw [one_mul] at hc
  refine ⟨c⁻¹,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (ρ.act 1).surjective x
  exact (show ρ.act 1 (ρ.act 1 y) = (↑c⁻¹ : F) • ρ.act 1 y by
    conv_rhs => rw [hc y]
    rw [← mul_smul,Units.inv_mul,one_smul])

theorem scalar_div {g h : G} (e : ∃ c : Fˣ, ∀ x, ρ.act g x = (c : F) • ρ.act h x) :
    Scalar ρ (g*h⁻¹) := by
  obtain ⟨c,hc⟩ := e
  obtain ⟨d,hd⟩ := ρ.act_mul g h⁻¹
  obtain ⟨r,hr⟩ := ρ.act_mul h h⁻¹
  obtain ⟨u,hu⟩ := scalar_one ρ
  rw [mul_inv_cancel] at hr
  refine ⟨d*c*(r⁻¹*u),fun x => ?_⟩
  rw [hd,hc,map_smul,Units.val_mul,Units.val_mul,Units.val_mul,mul_smul,mul_smul,
    mul_smul,← hu,hr,← mul_smul (↑r⁻¹ : F),Units.inv_mul,one_smul]

def scalars : Subgroup G where
  carrier := {g | Scalar ρ g}
  one_mem' := scalar_one ρ
  mul_mem' := by
    rintro g h ⟨c,hc⟩ ⟨d,hd⟩
    obtain ⟨r,hr⟩ := ρ.act_mul g h
    refine ⟨r*d*c,fun x => ?_⟩
    rw [hr,hd,hc,Units.val_mul,Units.val_mul,mul_smul,mul_smul]
  inv_mem' := by
    rintro g ⟨c,hc⟩
    obtain ⟨d,hd⟩ := scalar_one ρ
    rw [← one_mul g⁻¹]
    exact scalar_div ρ ⟨d*c⁻¹,fun x => by
      rw [hd,hc,Units.val_mul,mul_smul,← mul_smul (↑c⁻¹ : F),Units.inv_mul,one_smul]⟩

theorem comm_scalar {g h : G}
    (e : ∀ x, ρ.act g (ρ.act h x) = ρ.act h (ρ.act g x)) : ⁅g,h⁆ ∈ scalars ρ := by
  obtain ⟨c,hc⟩ := ρ.act_mul g h
  obtain ⟨d,hd⟩ := ρ.act_mul h g
  rw [commutatorElement_def,mul_assoc (g*h),← mul_inv_rev]
  exact scalar_div ρ ⟨c*d⁻¹,fun x => by
    rw [hc,hd,e,Units.val_mul,mul_smul,← mul_smul (↑d⁻¹ : F),Units.inv_mul,one_smul]⟩

theorem perfect_scalar (H : Subgroup G) [Group.IsPerfect H]
    (e : ∀ (g h : H) (x : V), ρ.act g.val (ρ.act h.val x) = ρ.act h.val (ρ.act g.val x)) :
    H ≤ scalars ρ := by
  conv_lhs => rw [← Subgroup.commutator_eq_self (H := H)]
  exact Subgroup.commutator_le.mpr fun g hg h hh => comm_scalar ρ (e ⟨g,hg⟩ ⟨h,hh⟩)

variable {A B : Type*} [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    (P : Pair F G V A B)

theorem scalar_stabilizes (x : V) (g : G) (hg : g ∈ scalars P.D.action) :
    g ∈ P.solutions x x := by
  obtain ⟨c,hc⟩ := hg
  refine ⟨scale c⁻¹ 1,1,?_⟩
  rw [Pair.move_apply,Context.move_apply,hc,scale_act,Units.val_one,Units.val_one,op_one,op_one,
    one_smul,one_smul,← mul_smul,Units.inv_mul,one_smul]

theorem scalar_test (h : scalars P.D.action = ⊤) (x y : V) (g : G) :
    g ∈ P.solutions x y ↔ 1 ∈ P.solutions x y := by
  have hg := scalar_stabilizes P x g (by rw [h]; exact Subgroup.mem_top _)
  exact ⟨fun he => by simpa using P.compose (P.inverse hg) he,
    fun he => by simpa using P.compose hg he⟩

end GI.Auxiliary.SingleExponential.Model
