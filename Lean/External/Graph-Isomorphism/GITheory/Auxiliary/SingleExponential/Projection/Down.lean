module

public import GITheory.Auxiliary.SingleExponential.Projection.Signature

@[expose] public section

/-!
# Restriction of scalars after sign correction

The coefficient algebras keep their unit groups. The defect of each
new projective multiplication is one or minus one in the base field.
The tail may be outside the normalized group, with an independent
choice of projective matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

namespace Signed

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : ProjectiveRight F G V} (r : Signed ρ)
    (k : Type*) [Field k] [Algebra k F] [Module k V] [IsScalarTower k F V]

def base : ProjectiveRight k G V where
  act g := (r.action.act g).restrictScalars k
  act_mul g h := by
    rcases r.sign g h with e|e
    · refine ⟨1,fun x => ?_⟩
      rw [Units.val_one,one_smul]
      change push x (r.matrix (g*h)) = push x (r.matrix g*r.matrix h)
      rw [e]
    · refine ⟨-1,fun x => ?_⟩
      rw [Units.val_neg,Units.val_one,neg_smul,one_smul]
      change push x (r.matrix (g*h)) = -push x (r.matrix g*r.matrix h)
      rw [e,push,Units.val_neg,unop_neg,LinearMap.neg_apply]
      rfl

variable {A B : Type*}
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    [Algebra k A] [IsScalarTower k Aᵐᵒᵖ V]
    [Algebra k B] [IsScalarTower k Bᵐᵒᵖ V]
    (P : Pair F G V A B) (s : Signed P.D.action)

def pair : Pair k G V A B where
  D := ⟨s.base k,s.identity,s.commute P.D.commutes⟩
  commutes := s.commute P.commutes
  cross := P.cross

theorem preserved (x y : V) : (pair k P s).solutions x y = P.solutions x y :=
  s.toChoice.preserved x y

theorem translated (K : Subgroup G) (c : Choice P.D.action)
    (s : Signed (P.D.action.comap K.subtype)) (x y : V) (z : G) :
    (pair k (P.pull K.subtype) s).solutions x ((c.action.act z).symm y) =
      {g : K | g.val*z ∈ P.solutions x y} := by
  refine (preserved k (P.pull K.subtype) s x ((c.action.act z).symm y)).trans ?_
  have hw : (P.pull K.subtype).solutions x ((c.action.act z).symm y) =
      ((Choice.pair P c).pull K.subtype).solutions x ((c.action.act z).symm y) := by
    ext g
    exact Set.ext_iff.mp (c.preserved x ((c.action.act z).symm y)).symm g.val
  exact hw.trans (c.translated x y K z)

end Signed

end GI.Auxiliary.SingleExponential.Model
