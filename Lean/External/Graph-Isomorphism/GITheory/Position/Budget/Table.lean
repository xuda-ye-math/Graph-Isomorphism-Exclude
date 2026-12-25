module

public import GITheory.Position.Budget.Product
public import GITheory.Position.Batches.Scheme

@[expose] public section

/-!
# Table of all mixed row constraints

Each entry uses the algebra of the target row. The product action
only sees the batch coordinates. Quantifying over all source rows
therefore tests all target algebras exactly once.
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

variable (t : ℕ) (x y : U)

def table : Table (D.batchGroup M U × Y) (Eligible X t) :=
  fun i j => {p | (productAction (D := D) (U := U) w t).act i p = j ∧
    E.passes x y p.1 p.2.val (E.testAlgebra (kernel (D.batchMap U w) j.val))}

include hc in
theorem pair_apply (p : D.batchGroup M U × Y)
    {L : Subgroup (D.batchGroup M U)} (a : (E.testAlgebra L)ˣ) (z : U) :
    (((E.pairLift hu p * forgetUnit a).val).unop z).val =
      D.action.act p.2.val (((E.lift p.1).val * a.val.val).unop z).val := by
  have h : forgetUnit a * complement hu p.2 = complement hu p.2 * forgetUnit a :=
    complement_commutes hu _ (E.test_central Y L hc a.val.property)
  rw [pairLift,mul_assoc,← h,← mul_assoc,Units.val_mul,row_mul,complement_apply]
  rfl

theorem table_eq :
    E.table (Y := Y) w t x y = (E.transport hu hc w t).cells x y := by
  funext i j
  ext p
  constructor
  · rintro ⟨hp,a,ha⟩
    exact ⟨_,⟨hp,forgetUnit a,⟨a,rfl⟩,rfl⟩,Subtype.ext ((E.pair_apply hu hc p a x).trans ha)⟩
  · rintro ⟨_,⟨hp,_,⟨a,rfl⟩,rfl⟩,ha⟩
    exact ⟨hp,a,(E.pair_apply hu hc p a x).symm.trans (congrArg Subtype.val ha)⟩

include hc hu in
theorem table_compatible :
    Compatible (productAction (D := D) (U := U) (Y := Y) w t) (E.table w t x y) := by
  rw [E.table_eq hu hc]
  exact Transport.compatible _ _ _

include hc in
theorem table_matches [DecidableEq X] (hu' : U = D.orbitSpan Y x.val)
    {I : Finset X} (hI : I.Nonempty) (ht : I.card ≤ t) (p : D.batchGroup M U × Y) :
    p ∈ Matches (productAction (D := D) (U := U) w t) (E.table w t x y) ↔
      E.passes x y p.1 p.2.val (E.extraFor w t .budget) := by
  rw [E.recombine x y p.1 p.2.val hu' hc _ (tests_nonempty w .budget hI ht)
    _ (E.mem_extraFor w t .budget)]
  let ρ := productAction (D := D) (U := U) (Y := Y) w t
  constructor
  · intro h L hL
    obtain ⟨I,hI',ht',A,J,ha,hj,rfl⟩ := hL
    let j : Eligible X t := ⟨(I,A,J),hI',ht',ha,hj⟩
    have he : p ∈ E.table w t x y (ρ.act j p⁻¹) (ρ.act (ρ.act j p⁻¹) p) := h _
    rw [ρ.inv_act] at he
    exact he.2
  · intro h i
    let j := ρ.act i p
    obtain ⟨hi,he,ha,hj⟩ := j.property
    exact ⟨rfl,h _ ⟨j.val.1,hi,he,j.val.2.1,j.val.2.2,ha,hj,rfl⟩⟩

end Corrections
end GI.Position.Batches.Context
