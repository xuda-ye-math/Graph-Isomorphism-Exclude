module

public import GITheory.LogSquared.Classical.Permuted
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# An integral anti-isometry of the doubled multiplier

Choose a sum of two squares equal to minus one in the prime field.
Integer coefficients act on any additive parameter group of exponent
dividing that prime and commute with every additive symmetry. The
central group needs no extra scalar structure.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

variable {U Z K : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    (a b : ℤ)

def turn (x : U × U) : U × U :=
  (a • x.1 - b • x.2, b • x.1 + a • x.2)

theorem turn_add (x y : U × U) : turn a b (x+y) = turn a b x + turn a b y := by
  ext <;> simp only [turn,Prod.fst_add,Prod.snd_add,smul_add] <;> abel

variable (h : ∀ x : U, (a^2 + b^2) • x = -x)

def rotation : (U × U) ≃+ (U × U) where
  toFun := turn a b
  invFun := turn (-a) b
  left_inv := by
    intro x
    have he : turn (-a) b (turn a b x) =
        (-((a^2+b^2) • x.1),-((a^2+b^2) • x.2)) := by
      ext <;> simp only [turn] <;> module
    rw [he,h,h,neg_neg,neg_neg]
  right_inv := by
    intro x
    have he : turn a b (turn (-a) b x) =
        (-((a^2+b^2) • x.1),-((a^2+b^2) • x.2)) := by
      ext <;> simp only [turn] <;> module
    rw [he,h,h,neg_neg,neg_neg]
  map_add' := turn_add a b

theorem rotation_commutes (p : U ≃+ U) (x : U × U) :
    p.prodCongr p (rotation a b h x) = rotation a b h (p.prodCongr p x) := by
  change (p (a • x.1 - b • x.2),p (b • x.1 + a • x.2)) =
    (a • p x.1 - b • p x.2,b • p x.1 + a • p x.2)
  rw [map_sub,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul]

variable (D : Data U Z K)

theorem rotation_form (x y : U × U) :
    D.doubleForm (rotation a b h x) (rotation a b h y) = -D.doubleForm x y := by
  have he : D.doubleForm (turn a b x) (turn a b y) =
      D.c ((a^2+b^2) • x.1) y.1 + D.c ((a^2+b^2) • x.2) y.2 := by
    simp only [turn,doubleForm,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,map_sub,
      AddMonoidHom.add_apply,AddMonoidHom.sub_apply,map_zsmul,AddMonoidHom.smul_apply]
    module
  change D.doubleForm (turn a b x) (turn a b y) = -(D.c x.1 y.1 + D.c x.2 y.2)
  rw [he,h,h,map_neg,map_neg,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_add]

theorem rotation_cancels : D.doubled.Cancels (rotation a b h) := by
  intro z w
  change (↑(D.χ (ofAdd (D.doubleForm z w))) : K) *
    ↑(D.χ (ofAdd (D.doubleForm (rotation a b h z) (rotation a b h w)))) = 1
  rw [rotation_form,← Units.val_mul,← map_mul,← ofAdd_add,add_neg_cancel,ofAdd_zero,
    map_one,Units.val_one]

theorem coefficients (p : ℕ) [Fact p.Prime] (hp : ∀ x : U, p • x = 0) :
    ∃ a b : ℤ, ∀ x : U, (a^2+b^2) • x = -x := by
  obtain ⟨u,v,_,_,he⟩ := Nat.sq_add_sq_zmodEq p (-1)
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp he.symm
  refine ⟨u,v,fun x => ?_⟩
  have hz : ((p : ℤ)*c) • x = 0 := by
    rw [mul_comm,mul_smul,natCast_zsmul,hp,smul_zero]
  rw [← hc,sub_smul,neg_one_smul] at hz
  exact sub_eq_zero.mp hz

end GI.LogSquared.Classical.Twist.Data
