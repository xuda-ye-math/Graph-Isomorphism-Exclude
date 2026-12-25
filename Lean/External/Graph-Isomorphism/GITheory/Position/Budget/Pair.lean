module

public import GITheory.Position.Budget.Complement
public import GITheory.Position.Algebra.Conjugate

@[expose] public section

/-!
# Lifting the independent product

The batch and complement commute on the cyclic span. Both defects
therefore belong to the unit group of every test algebra.
-/

namespace GI.Position.Batches.Context

open BudgetTest Module

universe u v

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V} {x : U}
  (hu : U = D.orbitSpan Y x.val)
namespace Corrections

variable (E : D.Corrections M U) (hc : D.Commutes Y M)

def pairLift (p : D.batchGroup M U × Y) := E.lift p.1 * complement hu p.2

theorem pair_one : E.pairLift hu 1 = 1 := by
  simp only [pairLift,Prod.fst_one,Prod.snd_one,lift_one,complement_one,mul_one]

theorem batch_defect (g h : D.batchGroup M U) (L : Subgroup (D.batchGroup M U)) :
    ∃ u : (E.testAlgebra L)ˣ, E.lift g * E.lift h = E.lift (g*h) * forgetUnit u := by
  obtain ⟨a,ha⟩ := E.lift_mul g h
  exact ⟨includeUnit (E.induced_le L) a, Units.ext ha⟩

include hc in
theorem pair_mul (p q : D.batchGroup M U × Y) (L : Subgroup (D.batchGroup M U)) :
    ∃ u : (E.testAlgebra L)ˣ,
      E.pairLift hu p * E.pairLift hu q = E.pairLift hu (p*q) * forgetUnit u := by
  obtain ⟨a,ha⟩ := E.batch_defect p.1 q.1 L
  obtain ⟨b,hb⟩ := complement_mul hu p.2 q.2 (E.testAlgebra L)
  have hm : E.lift q.1 * complement hu p.2 = complement hu p.2 * E.lift q.1 :=
    complement_commutes hu p.2 (D.restricted_central Y U hc q.1.property.1 (E.carries q.1))
  have he : forgetUnit a * complement hu (p.2*q.2) =
      complement hu (p.2*q.2) * forgetUnit a :=
    complement_commutes hu _ (E.test_central Y L hc a.val.property)
  refine ⟨a*b,?_⟩
  simp only [pairLift, Prod.fst_mul,Prod.snd_mul]
  rw [← mul_assoc,mul_assoc (E.lift p.1),← hm,← mul_assoc,ha,
    mul_assoc _ (complement hu p.2),hb,mul_assoc,← mul_assoc (forgetUnit a),he]
  simp only [forgetUnit,map_mul,mul_assoc]

theorem slide_unit {L K : Subgroup (D.batchGroup M U)} {g : D.batchGroup M U}
    (h : ∀ l ∈ L, g⁻¹*l*g ∈ K) (a : (E.testAlgebra L)ˣ) :
    ∃ b : (E.testAlgebra K)ˣ, forgetUnit a * E.lift g = E.lift g * forgetUnit b := by
  let z := (E.lift g)⁻¹ * forgetUnit a * E.lift g
  have hz : z.val ∈ E.testAlgebra K := E.unitSection.conjugate_span h a.val.property
  have hi : (↑z⁻¹ : RowEnd F U) ∈ E.testAlgebra K := by
    rw [show z⁻¹ = (E.lift g)⁻¹ * forgetUnit a⁻¹ * E.lift g by
      simp [z,forgetUnit,mul_assoc]]
    exact E.unitSection.conjugate_span h (↑a⁻¹ : E.testAlgebra L).property
  refine ⟨localUnit z hz hi,?_⟩
  have e : forgetUnit (localUnit z hz hi) = z := Units.ext rfl
  rw [e]
  simp [z,mul_assoc]

end Corrections
end GI.Position.Batches.Context
