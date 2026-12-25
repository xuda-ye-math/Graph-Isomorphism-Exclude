module

public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary transformations of a hyperbolic plane

The two outer coordinates form a hyperbolic plane around an arbitrary
middle module. Products of transvections give determinant one directly,
without choosing any basis for the middle coordinates.
-/

namespace GI.Height.OuterBudget.Unitary.Plane

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

local notation "P" => F × W × F

def column (x : W) (z : F) : (P) ≃ₗ[F] (P) :=
  LinearEquiv.transvection (f := LinearMap.fst F F (W × F)) (v := (0,x,z)) rfl

theorem column_apply (x : W) (z : F) (v : P) :
    column x z v = (v.1,v.2.1 + v.1 • x,v.2.2 + z*v.1) := by
  change v + v.1 • ((0,x,z) : P) = _
  simp [Prod.ext_iff,mul_comm]

theorem column_det (x : W) (z : F) : LinearEquiv.det (column x z) = 1 :=
  LinearEquiv.transvection.det_eq_one _

def row (f : W →ₗ[F] F) : (P) ≃ₗ[F] (P) :=
  LinearEquiv.transvection
    (f := f.comp ((LinearMap.fst F W F).comp (LinearMap.snd F F (W × F))))
    (v := (0,0,-1)) (f.map_zero)

theorem row_apply (f : W →ₗ[F] F) (v : P) : row f v = (v.1,v.2.1,v.2.2 - f v.2.1) := by
  change v + f v.2.1 • ((0,0,-1) : P) = _
  simp [Prod.ext_iff,sub_eq_add_neg]

theorem row_det (f : W →ₗ[F] F) : LinearEquiv.det (row f) = 1 :=
  LinearEquiv.transvection.det_eq_one _

variable (W)

def upper (a : F) : (P) ≃ₗ[F] (P) :=
  LinearEquiv.transvection
    (f := (LinearMap.snd F W F).comp (LinearMap.snd F F (W × F))) (v := (a,0,0)) rfl

theorem upper_apply (a : F) (v : P) : upper W a v = (v.1 + a*v.2.2,v.2.1,v.2.2) := by
  change v + v.2.2 • ((a,0,0) : P) = _
  simp [Prod.ext_iff,mul_comm]

theorem upper_det (a : F) : LinearEquiv.det (upper W a) = 1 :=
  LinearEquiv.transvection.det_eq_one _

def exchange (a : F) : (P) ≃ₗ[F] (P) :=
  upper W a⁻¹ * column (0 : W) (-a) * upper W a⁻¹

theorem exchange_apply (a : F) (ha : a ≠ 0) (v : P) :
    exchange W a v = (a⁻¹*v.2.2,v.2.1,-a*v.1) := by
  rw [exchange,mul_apply_eq_comp,mul_apply_eq_comp,upper_apply,column_apply,upper_apply]
  simp only [Prod.ext_iff,smul_zero,add_zero,true_and]
  constructor <;> field_simp <;> ring

theorem exchange_det (a : F) : LinearEquiv.det (exchange W a) = 1 := by
  rw [exchange,map_mul,map_mul,column_det,upper_det,one_mul,one_mul]

def diagonal (a : F) : (P) ≃ₗ[F] (P) := exchange W a * exchange W (-1 : F)

theorem diagonal_apply (a : F) (ha : a ≠ 0) (v : P) :
    diagonal W a v = (a⁻¹*v.1,v.2.1,a*v.2.2) := by
  rw [diagonal,mul_apply_eq_comp,exchange_apply W (-1 : F) (neg_ne_zero.mpr one_ne_zero),
    exchange_apply W _ ha]
  simp

theorem diagonal_det (a : F) : LinearEquiv.det (diagonal W a) = 1 := by
  rw [diagonal,map_mul,exchange_det,exchange_det,one_mul]

end GI.Height.OuterBudget.Unitary.Plane
