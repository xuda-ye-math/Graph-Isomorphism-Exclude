module

public import GITheory.Auxiliary.SingleExponential.Operators.Anchor
public import GITheory.Auxiliary.Residue.Rule
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Operator prescriptions as identity-coordinate problems

The domain and coefficient field move together. Precomposing by the
inverse domain map cancels the scalar motion on the values, so every
transported operator is still linear over the native field.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Pencil

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C D : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup D] [Module K D]

def after (D : Type*) [AddCommGroup D] [Module K D] (f : End K C) : End K (D →ₗ[K] C) where
  toFun z := f.comp z
  map_add' x y := LinearMap.ext fun v => map_add f (x v) (y v)
  map_smul' r x := LinearMap.ext fun v => map_smul f r (x v)

def post (K D : Type*) [Field K] [Algebra K C] [AddCommGroup D] [Module K D] :
    C →ₐ[K] RowEnd K (D →ₗ[K] C) where
  toFun a := op (after D (LinearMap.mulRight K a))
  map_one' := row_ext fun x => LinearMap.ext fun v => mul_one (x v)
  map_mul' a b := row_ext fun x => LinearMap.ext fun v => (mul_assoc (x v) a b).symm
  map_zero' := row_ext fun x => LinearMap.ext fun v => mul_zero (x v)
  map_add' a b := row_ext fun x => LinearMap.ext fun v => mul_add (x v) a b
  commutes' r := row_ext fun x => LinearMap.ext fun v => by
    change x v * algebraMap K C r = r • x v
    rw [Algebra.smul_def,Algebra.commutes]

def pre (K D : Type*) [Field K] [Algebra K C] [AddCommGroup D] [Module K D] :
    Cᵐᵒᵖ →ₐ[K] RowEnd K (D →ₗ[K] C) where
  toFun a := op (after D (LinearMap.mulLeft K a.unop))
  map_one' := row_ext fun x => LinearMap.ext fun v => one_mul (x v)
  map_mul' a b := row_ext fun x => LinearMap.ext fun v => mul_assoc b.unop a.unop (x v)
  map_zero' := row_ext fun x => LinearMap.ext fun v => zero_mul (x v)
  map_add' a b := row_ext fun x => LinearMap.ext fun v => add_mul a.unop b.unop (x v)
  commutes' r := row_ext fun x => LinearMap.ext fun v => (Algebra.smul_def r (x v)).symm

variable (B : Coefficients K G C) (ρ : Semi B.σ D)

def translate (g : G) (z : D →ₗ[K] C) : D →ₗ[K] C where
  toFun v := B.γ g⁻¹ (z (ρ.act g⁻¹ v))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' r v := by
    rw [ρ.act_smul,map_smul,B.smul,inv_inv,← RingAut.mul_apply,← map_mul B.σ,
      inv_mul_cancel,map_one]
    rfl

def action : Semi B.σ (D →ₗ[K] C) where
  act g := {
    toFun := translate B ρ g
    map_zero' := LinearMap.ext fun _ => map_zero (B.γ g⁻¹)
    map_add' x y := LinearMap.ext fun v =>
      map_add (B.γ g⁻¹) (x (ρ.act g⁻¹ v)) (y (ρ.act g⁻¹ v)) }
  act_one x := LinearMap.ext fun v => by
    change B.γ (1 : G)⁻¹ (x (ρ.act (1 : G)⁻¹ v)) = x v
    rw [inv_one,map_one,ρ.act_one]
    rfl
  act_mul g h x := LinearMap.ext fun v => by
    change B.γ (g*h)⁻¹ (x (ρ.act (g*h)⁻¹ v)) =
      B.γ h⁻¹ (B.γ g⁻¹ (x (ρ.act g⁻¹ (ρ.act h⁻¹ v))))
    rw [mul_inv_rev,map_mul B.γ,ρ.act_mul]
    rfl
  act_smul g r x := LinearMap.ext fun v => B.smul g⁻¹ r (x (ρ.act g⁻¹ v))

variable (t : D) (ht : ∀ g, ρ.act g t = t)

def anchor : Anchor B (D →ₗ[K] C) where
  ρ := action B ρ
  post := post K D
  pre := pre K D
  cross a b := row_ext fun x => LinearMap.ext fun v => (mul_assoc b.unop (x v) a).symm
  move_post g a x := LinearMap.ext fun v => map_mul (B.γ g⁻¹) (x (ρ.act g⁻¹ v)) a
  move_pre g a x := LinearMap.ext fun v => map_mul (B.γ g⁻¹) a (x (ρ.act g⁻¹ v))
  read := { toFun := fun x => x t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  read_post _ _ := rfl
  read_pre _ _ := rfl
  read_act g x := congrArg (fun v => B.γ g⁻¹ (x v)) (ht g⁻¹)

theorem equation (x y : D →ₗ[K] C) (g : G) (s : Cˣ) :
    (anchor B ρ t ht).move g s x = y ↔
      ∀ v, x v * s.val = s.val * B.γ g (y (ρ.act g v)) := by
  rw [Anchor.move_iff,LinearMap.ext_iff]
  change (∀ v, x v * s.val = s.val * B.γ (g⁻¹)⁻¹ (y (ρ.act (g⁻¹)⁻¹ v))) ↔ _
  rw [inv_inv]

theorem destination (x y : D →ₗ[K] C) (g : G) (s : Cˣ) :
    (anchor B ρ t ht).move g s x = y ↔
      ∀ v, B.γ g⁻¹ (x v) * (B.send g⁻¹ s).val =
        (B.send g⁻¹ s).val * y (ρ.act g v) := by
  rw [equation]
  apply forall_congr'
  intro v
  rw [← (B.γ g⁻¹).injective.eq_iff,map_mul,map_mul,← RingAut.mul_apply,
    ← map_mul B.γ,inv_mul_cancel,map_one]
  rfl

theorem dimension [FiniteDimensional K D] :
    finrank K (D →ₗ[K] C) = finrank K D * finrank K C := Module.finrank_linearMap K K D C

end GI.Auxiliary.SingleExponential.Operators.Pencil

namespace GI.Auxiliary.Residue.Rule

open GI.Auxiliary.SingleExponential.Operators

variable {K G C D : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup D] [Module K D] (P : Rule K G D C C)
    (t : D) (ht : ∀ g, P.action.act g t = t)

def anchor : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) (D →ₗ[K] C) :=
  Pencil.anchor Coefficients.constant (Semi.ofLinear P.action) t ht

theorem anchor_iff (g : G) (s : Cˣ) :
    (P.anchor t ht).move g s P.left = P.right ↔
      ∀ v, P.left v * s.val = s.val * P.right (P.action.act g v) :=
  Pencil.equation Coefficients.constant (Semi.ofLinear P.action) t ht _ _ _ _

end GI.Auxiliary.Residue.Rule
