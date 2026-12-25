module

public import GITheory.Algebra.Finite.Projective
public import GITheory.Abelian.Letters.Lift
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

@[expose] public section

/-!
# A central lift on the dual space

The chosen operators act on the right. Pullback of linear forms
reverses the order again, giving a genuine left action of the group
of all scalar lifts. The chosen identity lift can be arbitrary.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra GI.Abelian.Letters Module

variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
  (ρ : ProjectiveRight F H V)

theorem identity_scalar : ∃ c : Fˣ, ∀ v, ρ.act 1 v = (c : F) • v := by
  obtain ⟨a,ha⟩ := ρ.act_mul 1 1
  rw [one_mul] at ha
  refine ⟨a⁻¹,fun v => ?_⟩
  obtain ⟨u,rfl⟩ := (ρ.act 1).surjective v
  conv_rhs => rw [ha u]
  rw [← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

def lifts : Subgroup (H × (End F (Dual F V))ˣ) where
  carrier := {x | ∃ a : Fˣ, ∀ (φ : Dual F V) (v : V),
    φ (ρ.act x.1 v) = (a : F) • (x.2.val φ) v}
  one_mem' := by
    obtain ⟨a,ha⟩ := identity_scalar ρ
    refine ⟨a,fun φ v => ?_⟩
    change φ (ρ.act 1 v) = (a : F) • φ v
    rw [ha,map_smul]
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨c,hc⟩
    obtain ⟨d,hd⟩ := ρ.act_mul x.1 y.1
    refine ⟨d*(c*a),fun φ v => ?_⟩
    change φ (ρ.act (x.1*y.1) v) = _ • (x.2.val (y.2.val φ)) v
    rw [hd,map_smul,hc,ha,Units.val_mul,Units.val_mul,mul_smul,mul_smul]
  inv_mem' := by
    rintro x ⟨a,ha⟩
    obtain ⟨d,hd⟩ := ρ.act_mul x.1 x.1⁻¹
    obtain ⟨c,hc⟩ := identity_scalar ρ
    rw [mul_inv_cancel] at hd
    refine ⟨d⁻¹*(c*a⁻¹),fun φ v => ?_⟩
    obtain ⟨u,rfl⟩ := (ρ.act x.1).surjective v
    have h : x.2.val (x.2.inv φ) = φ := DFunLike.congr_fun x.2.val_inv φ
    have he := congrArg φ (hd u)
    rw [hc,map_smul,map_smul] at he
    change φ (ρ.act x.1⁻¹ (ρ.act x.1 u)) = _ • (x.2.inv φ) (ρ.act x.1 u)
    rw [ha,h,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← mul_smul (a⁻¹ : Fˣ).val (a : F),
      ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul,he,← mul_smul,
      ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

def dualLift : Lift (lifts ρ) H (End F (Dual F V)) where
  q := (MonoidHom.fst _ _).comp (lifts ρ).subtype
  f := (MonoidHom.snd _ _).comp (lifts ρ).subtype
  rep g := ⟨(g,LinearMap.GeneralLinearGroup.ofLinearEquiv (ρ.act g).dualMap),
    1,fun φ v => (one_smul F (φ (ρ.act g v))).symm⟩
  section_eq _ := rfl
  central x hx y := by
    change x.val.1 = 1 at hx
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨c,hc⟩ := identity_scalar ρ
    have he (φ : Dual F V) : (a : F) • x.val.2.val φ = (c : F) • φ := by
      ext v
      change (a : F) • (x.val.2.val φ) v = (c : F) • φ v
      rw [← ha,hx,hc,map_smul]
    apply Units.ext
    apply LinearMap.ext
    intro φ
    change x.val.2.val (y.val.2.val φ) = y.val.2.val (x.val.2.val φ)
    apply smul_right_injective _ a.ne_zero
    dsimp only
    rw [he,← map_smul y.val.2.val (a : F),he,map_smul]

theorem lift_factor (g : lifts ρ) :
    ∃ a : Fˣ, ∀ (φ : Dual F V) (v : V),
      φ (ρ.act ((dualLift ρ).q g) v) = (a : F) • (((dualLift ρ).f g).val φ) v :=
  g.property

end GI.Vector.Coordinates.Alternating
