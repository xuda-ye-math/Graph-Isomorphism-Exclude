module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Intertwiner
public import GITheory.Auxiliary.SingleExponential.Projection.Signature

@[expose] public section

/-!
# The field acting on a one-sided extension

The center of the simple image algebra acts by its actual operators.
A matrix centralizing the image becomes linear over this field. The
field may differ on the two sides of the rectangle.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (D : Subalgebra F (RowEnd F V)) [IsSimpleRing D]

abbrev Center := Subring.center D

scoped instance centerField : Field (Center D) :=
  (IsSimpleRing.isField_center D).toField

def toEnd : Center D →+* End F V where
  toFun c := c.val.val.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' c d := by
    rw [mul_comm]
    rfl

scoped instance centerSpace : Module (Center D) V :=
  Module.compHom V (toEnd D)

theorem center_act (c : Center D) (x : V) : c • x = c.val.val.unop x := rfl

variable {D}

def over (u : (RowEnd F V)ˣ) (h : ∀ a ∈ D, Commute u.val a) :
    V ≃ₗ[Center D] V where
  toAddEquiv := (asEquiv u).toAddEquiv
  map_smul' c x := congrArg (fun z : RowEnd F V => z.unop x)
    (h _ c.val.property).symm.eq

def centralScalar (u : (RowEnd F V)ˣ) (hu : u.val ∈ D)
    (hc : ∀ a ∈ D, Commute u.val a) : (Center D)ˣ :=
  let a : Center D := ⟨⟨_,hu⟩,Subring.mem_center_iff.mpr
    (fun z => Subtype.ext (hc _ z.property).symm.eq)⟩
  let _ : Nontrivial (RowEnd F V) :=
    ⟨⟨0,1,fun e => (zero_ne_one : (0 : D) ≠ 1) (Subtype.ext e)⟩⟩
  Units.mk0 a (fun h => u.ne_zero (congrArg (fun z : Center D => z.val.val) h))

theorem scalar_action (u : (RowEnd F V)ˣ) (hu : u.val ∈ D)
    (hc : ∀ a ∈ D, Commute u.val a) (x : V) :
    (centralScalar u hu hc).val • x = push x u := rfl

def centerUnit (c : (Center D)ˣ) : (RowEnd F V)ˣ :=
  Units.map (D.toSubring.subtype.toMonoidHom.comp
    (Subring.center D).subtype.toMonoidHom) c

theorem centerUnit_mem (c : (Center D)ˣ) : (centerUnit c).val ∈ D := c.val.val.property

theorem centerUnit_comm (c : (Center D)ˣ) (a : RowEnd F V) (ha : a ∈ D) :
    Commute (centerUnit c).val a :=
  (congrArg Subtype.val ((Subring.mem_center_iff.mp c.val.property)
    (⟨a,ha⟩ : D))).symm

end GI.Auxiliary.SingleExponential.Rectangle
