module

public import GITheory.Auxiliary.SingleExponential.Linearization.Matrices

@[expose] public section

/-!
# The representation on right-linear forms

A lift transports the argument by its inverse and the value by
its residue. These two changes cancel on the coefficient in the
right-linearity identity.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

structure Action (H : Type*) [Group H] where
  residue : H →* Wˣ
  normal : ∀ g, Normalizes C (residue g)
  move : H → End F U
  one : ∀ x, move 1 x = x
  mul : ∀ g h x, move (g*h) x = move h (move g x)
  first : ∀ g c x, move g (A.left c x) =
    A.left ((normal g).inverse.change c) (move g x)
  second : ∀ g c x, move g (A.post c x) =
    A.post ((normal g).inverse.change c) (move g x)
  project : ∀ g x, A.proj (move g x) = (normal g).inverse.change (A.proj x)

namespace Action

variable {A} {H : Type*} [Group H] (T : A.Action H)

abbrev twist (g : H) := (T.normal g).inverse.change

theorem commute (g : H) (c : C) :
    c.val * (T.residue g).val = (T.residue g).val * (T.twist g c).val := by
  change _ = _ * ((T.residue g)⁻¹.val * c.val * (T.residue g).val)
  rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

theorem commute_inv (g : H) (c : C) :
    (T.twist g⁻¹ c).val * (T.residue g).val = (T.residue g).val * c.val := by
  change ((T.residue g⁻¹)⁻¹.val * c.val * (T.residue g⁻¹).val) * _ = _
  rw [map_inv,inv_inv,mul_assoc,Units.inv_mul,mul_one]

def transform (g : H) : End F A.forms where
  toFun f := ⟨(LinearMap.mulRight F (T.residue g).val).comp (f.val.comp (T.move g⁻¹)),by
    intro c x
    change f.val (T.move g⁻¹ (A.post c x)) * (T.residue g).val =
      f.val (T.move g⁻¹ x) * (T.residue g).val * c.val
    rw [T.second,A.form,mul_assoc,T.commute_inv,mul_assoc]⟩
  map_add' f h := Subtype.ext (LinearMap.ext fun x =>
    show (f.val _ + h.val _) * (T.residue g).val = _ from add_mul _ _ _)
  map_smul' a f := Subtype.ext (LinearMap.ext fun x =>
    show (a • f.val _) * (T.residue g).val = _ from smul_mul_assoc _ _ _)

theorem apply (g : H) (f : A.forms) (x : U) :
    (T.transform g f).val x = f.val (T.move g⁻¹ x) * (T.residue g).val := rfl

theorem transform_copy (g : H) (x : W) :
    T.transform g (A.copy x) = A.copy (x * (T.residue g).val) := by
  apply Subtype.ext
  exact LinearMap.ext fun v => by
    rw [T.apply,A.copy_apply,A.copy_apply,T.project,mul_assoc,T.commute_inv,mul_assoc]

def rep : H →* A.ambient where
  toFun g := op (T.transform g)
  map_one' := A.equal fun f x => by
    change (T.transform 1 f).val x = f.val x
    rw [apply,inv_one,one,map_one,Units.val_one,mul_one]
  map_mul' g h := A.equal fun f x => by
    change (T.transform (g*h) f).val x = (T.transform h (T.transform g f)).val x
    rw [apply,apply,apply,mul_inv_rev,T.mul,map_mul,Units.val_mul,mul_assoc]

def matrix : H →* A.ambientˣ := T.rep.toHomUnits

theorem value (g : H) : (T.matrix g).val = op (T.transform g) := rfl

theorem read (g : H) : A.read (T.matrix g).val = (T.residue g).val := by
  change (T.transform g (A.copy 1)).val A.point = _
  rw [T.transform_copy,one_mul,A.read_copy]

end Action

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
