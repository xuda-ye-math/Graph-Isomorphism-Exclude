module

public import GITheory.Position.Budget.Action
public import GITheory.Position.Budget.Pair

@[expose] public section

/-!
# Product action for the independent batch table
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
  {G X : Type v} [Group G] (w : M →* Wreath G X)

abbrev productAction (t : ℕ) : RightAction (D.batchGroup M U × Y) (Eligible X t) :=
  (eligible (D.batchMap U w) t).comap (MonoidHom.fst _ _)

noncomputable def unitsAt (i : Row X) : Subgroup (RowEnd F U)ˣ :=
  (Units.map (E.testAlgebra (kernel (D.batchMap U w) i)).val.toMonoidHom).range

include hc in
theorem pair_slide (r : Row X) (p : D.batchGroup M U × Y)
    (a : (RowEnd F U)ˣ) (ha : a ∈ E.unitsAt w r) :
    ∃ b ∈ E.unitsAt w ((BudgetTest.action (D.batchMap U w)).act r p.1),
      a * E.pairLift hu p = E.pairLift hu p * b := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,hb⟩ := E.slide_unit (fun _ h => carry _ h p.1) a
  refine ⟨forgetUnit b,⟨b,rfl⟩,?_⟩
  have he : forgetUnit b * complement hu p.2 = complement hu p.2 * forgetUnit b :=
    complement_commutes hu _ (E.test_central Y _ hc b.val.property)
  change forgetUnit a * _ = _
  rw [pairLift, ← mul_assoc, hb, mul_assoc,he,mul_assoc]

noncomputable def transport (t : ℕ) : BudgetTest.Transport
    (productAction (D := D) (U := U) (Y := Y) w t) F U where
  lift := E.pairLift hu
  units r := E.unitsAt w r.val
  one := E.pair_one hu
  defect p q r := by
    obtain ⟨a,h⟩ := E.pair_mul hu hc p q (kernel (D.batchMap U w) r.val)
    exact ⟨forgetUnit a,⟨a,rfl⟩,h⟩
  slide r p a h := E.pair_slide hu hc w r.val p a h

end Corrections
end GI.Position.Batches.Context
