module

public import GITheory.Auxiliary.SingleExponential.Components.Fixed
public import GITheory.Auxiliary.SingleExponential.Rectangle.Action

@[expose] public section

/-!
# One-sided operators on the larger modules

The right lift multiplies on the right. The other lift multiplies
on the left by the inverse, so the two maps use the same order of
composition. No individual lift has to preserve the rectangle.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W} (h : Components.Fixed P R V U L)
    [Finite W]

def right (g : G) : (RowEnd F U)ˣ := rowUnit {
  toFun x := ⟨x.val * (P.lift g).val,h.liftU g _ (P.base g) x.val x.property⟩
  invFun x := ⟨x.val * ((P.lift g)⁻¹).val,h.liftU _ _ (P.inverse (P.base g)) x.val x.property⟩
  left_inv x := Subtype.ext (by dsimp; rw [mul_assoc,Units.mul_inv,mul_one])
  right_inv x := Subtype.ext (by dsimp; rw [mul_assoc,Units.inv_mul,mul_one])
  map_add' x y := Subtype.ext (add_mul x.val y.val _)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val _) }

def left (g : G) : (RowEnd F L)ˣ := rowUnit {
  toFun x := ⟨((R.lift g)⁻¹).val * x.val,h.liftL _ _ (R.inverse (R.base g)) x.val x.property⟩
  invFun x := ⟨(R.lift g).val * x.val,h.liftL _ _ (R.base g) x.val x.property⟩
  left_inv x := Subtype.ext (by dsimp; rw [← mul_assoc,Units.mul_inv,one_mul])
  right_inv x := Subtype.ext (by dsimp; rw [← mul_assoc,Units.inv_mul,one_mul])
  map_add' x y := Subtype.ext (mul_add _ x.val y.val)
  map_smul' r x := Subtype.ext (mul_smul_comm r _ x.val) }

theorem right_apply (g : G) (x : U) : (push x (right h g)).val = x.val*(P.lift g).val := rfl

theorem right_inv (g : G) (x : U) :
    (push x (right h g)⁻¹).val = x.val*((P.lift g)⁻¹).val := rfl

theorem left_apply (g : G) (x : L) : (push x (left h g)).val = ((R.lift g)⁻¹).val*x.val := rfl

theorem left_inv (g : G) (x : L) :
    (push x (left h g)⁻¹).val = (R.lift g).val*x.val := rfl

theorem right_normal (g : G) : Normalizes (F := F) (M := RowEnd F U) h.rightAct.range (right h g) := by
  constructor
  · rintro _ ⟨a,rfl⟩
    refine ⟨⟨_,(P.normal g).forward _ a.property⟩,row_ext fun x => Subtype.ext ?_⟩
    change x.val*((P.lift g).val*a.val*((P.lift g)⁻¹).val) =
      x.val*(P.lift g).val*a.val*((P.lift g)⁻¹).val
    simp only [mul_assoc]
  rintro _ ⟨a,rfl⟩
  refine ⟨⟨_,(P.normal g).backward _ a.property⟩,row_ext fun x => Subtype.ext ?_⟩
  change x.val*(((P.lift g)⁻¹).val*a.val*(P.lift g).val) =
    x.val*((P.lift g)⁻¹).val*a.val*(P.lift g).val
  simp only [mul_assoc]

theorem left_normal (g : G) : Normalizes (F := F) (M := RowEnd F L) h.leftAct.range (left h g) := by
  constructor
  · rintro _ ⟨a,rfl⟩
    refine ⟨op ⟨_,(R.normal g).forward _ a.unop.property⟩,row_ext fun x => Subtype.ext ?_⟩
    change (R.lift g).val*a.unop.val*((R.lift g)⁻¹).val*x.val =
      (R.lift g).val*(a.unop.val*(((R.lift g)⁻¹).val*x.val))
    simp only [mul_assoc]
  rintro _ ⟨a,rfl⟩
  refine ⟨op ⟨_,(R.normal g).backward _ a.unop.property⟩,row_ext fun x => Subtype.ext ?_⟩
  change ((R.lift g)⁻¹).val*a.unop.val*(R.lift g).val*x.val =
    ((R.lift g)⁻¹).val*(a.unop.val*((R.lift g).val*x.val))
  simp only [mul_assoc]

def first : Family F G (RowEnd F U) where
  coeff := h.rightAct.range
  lift := right h
  normal := right_normal h
  one := ⟨⟨_,P.one⟩,rfl⟩
  factor g k := by
    refine ⟨⟨_,P.factor g k⟩,row_ext fun x => Subtype.ext ?_⟩
    change x.val*(P.lift g*P.lift k*(P.lift (g*k))⁻¹).val =
      x.val*(P.lift g).val*(P.lift k).val*((P.lift (g*k))⁻¹).val
    simp only [Units.val_mul,mul_assoc]

def second : Family F G (RowEnd F L) where
  coeff := h.leftAct.range
  lift := left h
  normal := left_normal h
  one := ⟨op ⟨_,inverse_mem R.coeff R.one⟩,rfl⟩
  factor g k := by
    refine ⟨op ⟨_,inverse_mem R.coeff (R.factor g k)⟩,row_ext fun x => Subtype.ext ?_⟩
    change ((R.lift g*R.lift k*(R.lift (g*k))⁻¹)⁻¹).val*x.val =
      (R.lift (g*k)).val*(((R.lift k)⁻¹).val*(((R.lift g)⁻¹).val*x.val))
    simp only [mul_inv_rev,inv_inv,Units.val_mul,mul_assoc]

end GI.Auxiliary.SingleExponential.Rectangle
