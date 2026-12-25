module

public import GITheory.Auxiliary.SingleExponential.Projection.Lifts

@[expose] public section

/-!
# Coefficients in the image of an arbitrary right action

The side procedures work with concrete subalgebras of endomorphisms.
Pass to the image even for a nonfaithful correction. Its units lift and
can absorb the scalar of any chosen projective matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable (F A V : Type*) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup V] [Module F V] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]

def coeff : A →ₐ[F] RowEnd F V where
  toFun a := op (Algebra.lsmul F F V (op a))
  map_one' := row_ext fun x => by
    change op (1 : A) • x = x
    rw [op_one,one_smul]
  map_mul' a b := row_ext fun x => by
    change op (a*b) • x = op b • op a • x
    rw [op_mul,mul_smul]
  map_zero' := row_ext fun x => by
    change op (0 : A) • x = 0
    rw [op_zero,zero_smul]
  map_add' a b := row_ext fun x => by
    change op (a+b) • x = op a • x + op b • x
    rw [op_add,add_smul]
  commutes' a := row_ext fun x => by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change op (a • (1 : A)) • x = a • x
    rw [op_smul,op_one,smul_assoc,one_smul]

abbrev image := (coeff F A V).range

def imageUnit (u : Aˣ) : (image F A V)ˣ :=
  Units.map (coeff F A V).rangeRestrict.toMonoidHom u

theorem preimage [Module.Finite F A] (v : (image F A V)ˣ) :
    ∃ a : Aˣ, imageUnit F A V a = v := by
  let π : A →ₐ[F] image F A V := (coeff F A V).rangeRestrict
  obtain ⟨a,ha⟩ := units_surjective F (A := A) (B := ↥(image F A V))
    π.toRingHom (coeff F A V).rangeRestrict_surjective v
  exact ⟨a,Units.ext ha⟩

variable {F A V}

def scale (r : Fˣ) (u : Aˣ) : Aˣ :=
  Units.map (algebraMap F A).toMonoidHom r * u

theorem linear (a : A) (r : F) (x : V) :
    op a • r • x = r • op a • x :=
  map_smul (Algebra.lsmul F F V (op a)) r x

theorem scale_act (r : Fˣ) (u : Aˣ) (x : V) :
    op (scale r u).val • x = (r : F) • op u.val • x := by
  change op (algebraMap F A r.val * u.val) • x = _
  rw [op_mul,mul_smul,Algebra.algebraMap_eq_smul_one,op_smul,op_one,smul_assoc,one_smul,
    linear]

namespace Lifts

variable {G : Type*} [Group G] {ρ : ProjectiveRight F G V} (L : Lifts ρ)
    (A : Type*) [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    (hc : ∀ g x (a : A), ρ.act g (op a • x) = op a • ρ.act g x)

def side : Side F L.group V where
  coeff := image F A V
  action := L.action
  commute := by
    rintro g _ ⟨a,rfl⟩
    obtain ⟨c,h⟩ := L.coherent g
    refine row_ext fun x => ?_
    change op a • push x (L.action g) = push (op a • x) (L.action g)
    rw [h,h,hc,linear]

theorem forward (t : L.group) (a : Aˣ) :
    ∃ u : (L.side A hc).coeffˣ, ∀ x,
      push x ((L.side A hc).matrix (t,u)) = op a.val • ρ.act (L.label t) x := by
  obtain ⟨c,h⟩ := L.coherent t
  refine ⟨imageUnit F A V (scale c⁻¹ a),fun x => ?_⟩
  change op (scale c⁻¹ a).val • push x (L.action t) = _
  rw [h,scale_act,linear,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

theorem backward [Module.Finite F A] (t : L.group) (u : (L.side A hc).coeffˣ) :
    ∃ a : Aˣ, ∀ x,
      push x ((L.side A hc).matrix (t,u)) = op a.val • ρ.act (L.label t) x := by
  obtain ⟨c,h⟩ := L.coherent t
  obtain ⟨a,rfl⟩ := preimage F A V u
  refine ⟨scale c a,fun x => ?_⟩
  change op a.val • push x (L.action t) = _
  rw [h,scale_act,linear]

end Lifts

end GI.Auxiliary.SingleExponential.Model
