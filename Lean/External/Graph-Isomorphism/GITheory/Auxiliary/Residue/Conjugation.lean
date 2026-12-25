module

public import GITheory.Auxiliary.Residue.Images
public import GITheory.Auxiliary.Residue.Spatial

@[expose] public section

/-!
# Conjugating a commutant by a right multiplier

The order here is the order of the right multipliers in the common
algebra. Left corrections from the coefficient algebra disappear
on the commutant, giving an actual linear group action.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

def rotate (F : Type*) [Field F] [Algebra F M] (u : Mˣ) : End F (End F M) where
  toFun t := (LinearMap.mulRight F u.val).comp (t.comp (LinearMap.mulRight F (u⁻¹).val))
  map_add' _ _ := LinearMap.ext fun _ => add_mul _ _ _
  map_smul' a _ := LinearMap.ext fun _ => smul_mul_assoc a _ _

namespace rotate

variable {C : Subalgebra F M} {u : Mˣ}

theorem apply (t : End F M) (x : M) : rotate F u t x = t (x*(u⁻¹).val)*u.val := rfl

theorem product (a b : Mˣ) (t : End F M) :
    rotate F (a*b) t = rotate F b (rotate F a t) := by
  ext x
  simp only [apply,mul_inv_rev,Units.val_mul,mul_assoc]

theorem left (u : Mˣ) (x : M) :
    rotate F u (LinearMap.mulLeft F x) = LinearMap.mulLeft F x := by
  ext y
  change x*(y*(u⁻¹).val)*u.val = x*y
  rw [mul_assoc,mul_assoc,Units.inv_mul,mul_one]

theorem identity (u : Mˣ) : rotate F u 1 = 1 := by
  ext x
  change x*(u⁻¹).val*u.val = x
  rw [mul_assoc,Units.inv_mul,mul_one]

theorem fixed [Finite M] (hu : u.val ∈ C) {t : End F M} (ht : t ∈ algebra C) :
    rotate F u t = t := by
  ext x
  rw [apply,(criterion C).mp ht _ _ (Projection.inverse_mem C hu),mul_assoc,
    Units.inv_mul,mul_one]

theorem stable (h : Normalizes C u) {t : End F M} (ht : t ∈ algebra C) :
    rotate F u t ∈ algebra C := by
  apply (criterion C).mpr
  intro x c hc
  have e : x*c*(u⁻¹).val = x*(u⁻¹).val*(u.val*c*(u⁻¹).val) := by
    simp only [mul_assoc,Units.inv_mul_cancel_left]
  rw [apply,e,(criterion C).mp ht _ _ (h.forward c hc),apply]
  simp only [mul_assoc,Units.inv_mul,mul_one]

end rotate

namespace Family

variable (E : Family F G M)

variable [Finite M]

def action : LinearRight F G (algebra E.coeff) where
  act g := ((rotate F (E.lift g)).comp (algebra E.coeff).val.toLinearMap).codRestrict
    (algebra E.coeff).toSubmodule
    (fun x => rotate.stable (E.normal g) x.property)
  act_one t := Subtype.ext (rotate.fixed E.one t.property)
  act_mul g h t := by
    apply Subtype.ext
    change rotate F (E.lift (g*h)) t.val = rotate F (E.lift h) (rotate F (E.lift g) t.val)
    let u := E.lift g * E.lift h * (E.lift (g*h))⁻¹
    have he : E.lift g * E.lift h = u * E.lift (g*h) := (inv_mul_cancel_right _ _).symm
    rw [← rotate.product,he,rotate.product,rotate.fixed (E.factor g h) t.property]

theorem act (g : G) (t : algebra E.coeff) :
    (E.action.act g t).val = rotate F (E.lift g) t.val := rfl

end Family

end GI.Auxiliary.Residue
