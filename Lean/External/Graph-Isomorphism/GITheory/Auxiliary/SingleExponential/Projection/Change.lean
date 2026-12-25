module

public import GITheory.Auxiliary.SingleExponential.Projection.Coefficients

@[expose] public section

/-!
# Changing projective sections before a translated comparison

The physical generator words need only give the prescribed matrix up
to a scalar. Use one representative at each label, taking the identity
matrix at the identity. The new section gives the same solutions.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable {F G V A B : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]

structure Choice (ρ : ProjectiveRight F G V) where
  matrix : G → (RowEnd F V)ˣ
  one : matrix 1 = 1
  valid : ∀ g, Matches ρ g (matrix g)

namespace Choice

variable {ρ : ProjectiveRight F G V} (c : Choice ρ)

def action : ProjectiveRight F G V where
  act g := asEquiv (c.matrix g)
  act_mul g h := by
    obtain ⟨u,hu⟩ := (c.valid g).mul (c.valid h)
    obtain ⟨v,hv⟩ := c.valid (g*h)
    refine ⟨v*u⁻¹,fun x => ?_⟩
    change push x (c.matrix (g*h)) = (↑(v*u⁻¹) : F) • push x (c.matrix g*c.matrix h)
    rw [hu,hv,Units.val_mul,mul_smul,← mul_smul (↑u⁻¹ : F),Units.inv_mul,one_smul]

theorem identity (x : V) : c.action.act 1 x = x := by
  change push x (c.matrix 1) = _
  rw [c.one,push_one]

theorem commute (h : ∀ g x (a : A), ρ.act g (op a • x) = op a • ρ.act g x)
    (g : G) (x : V) (a : A) :
    c.action.act g (op a • x) = op a • c.action.act g x := by
  obtain ⟨v,hv⟩ := c.valid g
  change push (op a • x) (c.matrix g) = op a • push x (c.matrix g)
  rw [hv,hv,h,linear]

variable {P : Pair F G V A B} (r : Choice P.D.action)

def pair (P : Pair F G V A B) (r : Choice P.D.action) : Pair F G V A B where
  D := ⟨r.action,r.identity,r.commute P.D.commutes⟩
  commutes := r.commute P.commutes
  cross := P.cross

theorem preserved (x y : V) : (pair P r).solutions x y = P.solutions x y := by
  ext g
  obtain ⟨u,hu⟩ := r.valid g
  constructor
  · rintro ⟨a,b,h⟩
    rw [Pair.move_apply,Context.move_apply] at h
    change op b.val • op a.val • push x (r.matrix g) = y at h
    rw [hu,linear a.val] at h
    exact ⟨scale u a,b,by rw [Pair.move_apply,Context.move_apply,scale_act]; exact h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨scale u⁻¹ a,b,?_⟩
    rw [Pair.move_apply,Context.move_apply] at h ⊢
    change op b.val • op (scale u⁻¹ a).val • push x (r.matrix g) = y
    rw [hu,scale_act,linear a.val,← mul_smul,Units.inv_mul,one_smul,h]

theorem translated (x y : V) (K : Subgroup G) (z : G) :
    ((pair P r).pull K.subtype).solutions x ((r.action.act z).symm y) =
      {g : K | g.val*z ∈ P.solutions x y} := by
  rw [← r.preserved x y]
  exact (pair P r).translated x y K z

end Choice

end GI.Auxiliary.SingleExponential.Model
