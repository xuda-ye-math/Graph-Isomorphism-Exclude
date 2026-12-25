module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Movement

@[expose] public section

/-!
# The joint projective action on the charged space

A right and an inverse left lift act simultaneously. The two central
fields are allowed to differ. Each defect is already a sign, so their
product lies in the original field.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W} (h : Components.Fixed P R V U L)

def post : P.coeff →ₐ[F] RowEnd F V where
  toFun a := op ((LinearMap.mulRight F a.val).restrict (p := V) (q := V)
    (fun x hx => h.right x hx a.val a.property))
  map_one' := row_ext fun x => Subtype.ext (mul_one x.val)
  map_mul' a b := row_ext fun x => Subtype.ext (mul_assoc x.val a.val b.val).symm
  map_zero' := row_ext fun x => Subtype.ext (mul_zero x.val)
  map_add' a b := row_ext fun x => Subtype.ext (mul_add x.val a.val b.val)
  commutes' a := row_ext fun x => Subtype.ext (by
    change x.val * algebraMap F W a = a • x.val
    rw [← Algebra.commutes,Algebra.smul_def])

def pre : R.coeffᵐᵒᵖ →ₐ[F] RowEnd F V where
  toFun b := op ((LinearMap.mulLeft F b.unop.val).restrict (p := V) (q := V)
    (fun x hx => h.left x hx b.unop.val b.unop.property))
  map_one' := row_ext fun x => Subtype.ext (one_mul x.val)
  map_mul' a b := row_ext fun x => Subtype.ext (mul_assoc b.unop.val a.unop.val x.val)
  map_zero' := row_ext fun x => Subtype.ext (zero_mul x.val)
  map_add' a b := row_ext fun x => Subtype.ext (add_mul a.unop.val b.unop.val x.val)
  commutes' a := row_ext fun x => Subtype.ext (by
    change algebraMap F W a * x.val = a • x.val
    rw [Algebra.smul_def])

abbrev A : Subalgebra F (RowEnd F V) := (post h).range
abbrev B : Subalgebra F (RowEnd F V) := (pre h).range

abbrev ringOf {T : Type*} [AddCommGroup T] [Module F T]
    (D : Subalgebra F (RowEnd F T)) : Ring D := inferInstance

scoped instance ring (V : Submodule F W) (D : Subalgebra F (RowEnd F V)) : Ring D :=
  ringOf D

namespace Movement

variable {h} [Finite W] (s : Movement h)

def acting (g : G) : V ≃ₗ[F] V where
  toFun x := ⟨((s.r g)⁻¹).val*x.val*(s.p g).val,h.move _ _ _ (s.hp g) (s.hr g) _ x.property⟩
  invFun x := ⟨(s.r g).val*x.val*((s.p g)⁻¹).val,h.back (s.hp g) (s.hr g) x.property⟩
  left_inv x := Subtype.ext (by
    dsimp
    rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one])
  right_inv x := Subtype.ext (by
    dsimp
    rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one])
  map_add' x y := Subtype.ext (by
    change _ * (x.val+y.val) * _ = _ * x.val * _ + _ * y.val * _
    rw [mul_add,add_mul])
  map_smul' t x := Subtype.ext (by
    change _ * (t • x.val) * _ = t • (_ * x.val * _)
    rw [mul_smul_comm,smul_mul_assoc])

theorem act (g : G) (x : V) :
    (s.acting g x).val = ((s.r g)⁻¹).val*x.val*(s.p g).val := rfl

theorem active (g : G) (x : V) (y : L)
    (hy : y.val = (push (⟨x.val,h.leU x.property⟩ : U) (s.a.lift g).matrix).val) :
    (s.acting g x).val = (push y (s.b.lift g).matrix).val := by
  rw [s.act,s.r_apply,hy,s.p_apply,mul_assoc]

theorem identity (x : V) : s.acting 1 x = x := by
  have hp := s.p_apply 1 ⟨x.val,h.leU x.property⟩
  have hr := s.r_apply 1 ⟨x.val,h.leL x.property⟩
  rw [s.a.one,push_one] at hp
  rw [s.b.one,push_one] at hr
  apply Subtype.ext
  rw [s.act,← show x.val = ((s.r 1)⁻¹).val*x.val from hr]
  exact hp.symm

def action : ProjectiveRight F G V where
  act := s.acting
  act_mul g k := by
    obtain ⟨c,hc⟩ := s.p_defect g k
    obtain ⟨d,hd⟩ := s.r_defect g k
    refine ⟨c*d,fun x => Subtype.ext ?_⟩
    rw [s.act,hc _ (h.idealU _ (h.leU x.property) _),hd _ (h.leL x.property),
      Submodule.coe_smul_of_tower,s.act,s.act,Units.val_mul,mul_smul,
      smul_mul_assoc,smul_mul_assoc]
    simp only [mul_assoc]

def pair : Pair F G V (A h) (B h) where
  D := {
    action := s.action
    one := s.identity
    commutes := by
      rintro g x ⟨_,a,rfl⟩
      apply Subtype.ext
      change ((s.r g)⁻¹).val*(x.val*a.val)*(s.p g).val =
        ((s.r g)⁻¹).val*x.val*(s.p g).val*a.val
      rw [mul_assoc _ _ (s.p g).val,s.p_central g a _ (h.leU x.property)]
      simp only [mul_assoc] }
  commutes := by
    rintro g x ⟨_,b,rfl⟩
    apply Subtype.ext
    change ((s.r g)⁻¹).val*(b.unop.val*x.val)*(s.p g).val =
      b.unop.val*(((s.r g)⁻¹).val*x.val*(s.p g).val)
    rw [s.r_central g b.unop _ (h.leL x.property),mul_assoc]
  cross := by
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ x
    exact Subtype.ext (mul_assoc b.unop.val x.val a.val)

end Movement

end GI.Auxiliary.SingleExponential.Rectangle
