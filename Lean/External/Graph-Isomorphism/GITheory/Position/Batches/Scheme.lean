module

public import GITheory.Position.Batches.Tests
public import GITheory.Position.Budget.Separation

@[expose] public section

/-!
# Two choices of batch tests

The original family fixes both the position and local action on every
additional point. The unconditional family fixes one more local slot
and watches only the positions of the remaining additional points.
Both schemes use the same span algebras and the same correction proof.
-/

namespace GI.Position.Batches

open Module WreathAction

universe u v

inductive Scheme where
  | full
  | budget

namespace Context.Corrections

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (s : Scheme)

def tests : Set (Subgroup (D.batchGroup M U)) :=
  match s with
  | .full => {L | IsTest w t L}
  | .budget => {L | ∃ I : Finset X, I.Nonempty ∧ I.card ≤ t ∧
      L ∈ BudgetTest.family (D.batchMap U w) I}

def extraFor : Subalgebra F (RowEnd F U) :=
  ⨅ L, ⨅ _ : L ∈ tests w t s, E.testAlgebra L

omit [Fintype X] in
theorem extraFor_full : E.extraFor w t .full = E.extra w t := rfl

omit [Fintype X] in
theorem induced_for : induced C U ≤ E.extraFor w t s :=
  le_iInf₂ fun L _ => E.induced_le L

omit [Fintype X] in
theorem test_le (L : Subgroup (D.batchGroup M U)) (hl : L ∈ tests w t s) :
    E.extraFor w t s ≤ E.testAlgebra L := iInf₂_le L hl

omit [Fintype X] in
theorem mem_extraFor (a : RowEnd F U) :
    a ∈ E.extraFor w t s ↔ ∀ L ∈ tests w t s, a ∈ E.testAlgebra L := by
  constructor
  · exact fun h L hl => E.test_le w t s _ hl h
  · intro h
    have ha : Algebra.adjoin F ({a} : Set (RowEnd F U)) ≤ E.extraFor w t s :=
      le_iInf₂ fun L hl => Algebra.adjoin_le (Set.singleton_subset_iff.mpr (h L hl))
    exact ha (Algebra.subset_adjoin (Set.mem_singleton _))

variable {t} {I : Finset X}

omit [Fintype X] in
theorem tests_nonempty (hI : I.Nonempty) (ht : I.card ≤ t) :
    (tests (D := D) (U := U) w t s).Nonempty := by
  cases s with
  | full => exact ⟨_,I,∅,hI,ht,by simp,by simp,rfl⟩
  | budget => exact ⟨_,I,hI,ht,∅,∅,by simp,by simp,rfl⟩

omit [Fintype X] in
theorem central_for (hI : I.Nonempty) (ht : I.card ≤ t) {Y : Subgroup H}
    (hc : D.Commutes Y M) : E.extraFor w t s ≤ D.central Y U := by
  obtain ⟨L,hL⟩ := tests_nonempty (D := D) (U := U) w s hI ht
  exact (E.test_le w t s _ hL).trans (E.test_central Y L hc)

theorem separates_for [Finite M] [Finite F] [FiniteDimensional F U]
    (base : s = .full → DoubleTest.{u,v}) (hw : Function.Injective w)
    (hI : I.Nonempty) (ht : I.card ≤ t) (K : Subgroup (D.batchGroup M U))
    [Group.IsPerfect K] (hk : (slots (D.batchMap U w)).support K ⊆ I)
    (h : ∀ k ∈ K, (E.lift k).val ∈ E.extraFor w t s) :
    ∀ k ∈ K, ∃ a : (induced C U)ˣ, (E.lift k).val = ((a : induced C U) : RowEnd F U) := by
  cases s with
  | full => exact E.separates w (base rfl) hw hI ht K hk h
  | budget =>
    let : Finite (D.batchGroup M U) := Finite.of_injective _
      (Subgroup.inclusion_injective (show D.batchGroup M U ≤ M from inf_le_left))
    let : Finite (End F U) := Module.finite_of_finite F
    let : Finite (RowEnd F U) := Finite.of_injective _ MulOpposite.unop_injective
    refine BudgetTest.separate E.unitSection _ (D.batchMap_injective U w hw) K I hk ?_
    intro U' J hu hj k hK
    exact E.test_le w t .budget _ ⟨I,hI,ht,U',J,hu,hj,rfl⟩ (h k hK)

end Context.Corrections

end GI.Position.Batches
