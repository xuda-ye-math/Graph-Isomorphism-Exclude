module

public import GITheory.Position.Batches.Entries

@[expose] public section

/-!
# The intersection of all small-support test algebras

For a fixed batch the position domain X consists only of its own slots.
The cardinality cutoff for the additional positions therefore uses the
batch size. The empty additional set is always admissible.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite WreathAction

universe u v

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [Fintype X] [DecidableEq X]

def batchMap (D : Context F H V C) (U : Submodule F V) (w : M →* Wreath G X) :
    D.batchGroup M U →* Wreath G X :=
  w.comp (Subgroup.inclusion (show D.batchGroup M U ≤ M from inf_le_left))

omit [Fintype X] [DecidableEq X] in
theorem batchMap_injective (D : Context F H V C) (U : Submodule F V) (w : M →* Wreath G X)
    (hw : Function.Injective w) : Function.Injective (D.batchMap U w) :=
  hw.comp (Subgroup.inclusion_injective _)

namespace Corrections

variable (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ)

def IsTest (L : Subgroup (D.batchGroup M U)) : Prop :=
  ∃ I J : Finset X, I.Nonempty ∧ I.card ≤ t ∧ Disjoint I J ∧
    J.card ≤ 1 + Nat.log 2 (Nat.card X) ∧ L = (slots (D.batchMap U w)).lock (I ∪ J)

def extra : Subalgebra F (RowEnd F U) := ⨅ L, ⨅ _ : IsTest w t L, E.testAlgebra L

omit [Fintype X] in
theorem induced_extra : induced C U ≤ E.extra w t :=
  le_iInf₂ fun L _ => E.induced_le L

omit [Fintype X] in
theorem extra_le (L : Subgroup (D.batchGroup M U)) (hl : IsTest w t L) :
    E.extra w t ≤ E.testAlgebra L := iInf₂_le L hl

variable {t} {I : Finset X}

omit [Fintype X] in
theorem extra_central (hI : I.Nonempty) (ht : I.card ≤ t) {Y : Subgroup H}
    (hc : D.Commutes Y M) : E.extra w t ≤ D.central Y U :=
  (E.extra_le w t _ ⟨I,∅,hI,ht,by simp,by simp,rfl⟩).trans (E.test_central Y _ hc)

theorem separates [Finite M] [Finite F] [FiniteDimensional F U]
    (base : DoubleTest.{u,v}) (hw : Function.Injective w)
    (hI : I.Nonempty) (ht : I.card ≤ t) (K : Subgroup (D.batchGroup M U))
    [Group.IsPerfect K] (hk : (slots (D.batchMap U w)).support K ⊆ I)
    (h : ∀ k ∈ K, (E.lift k).val ∈ E.extra w t) :
    ∀ k ∈ K, ∃ a : (induced C U)ˣ, (E.lift k).val = ((a : induced C U) : RowEnd F U) := by
  let : Finite (D.batchGroup M U) := Finite.of_injective _
    (Subgroup.inclusion_injective (show D.batchGroup M U ≤ M from inf_le_left))
  let : Finite (End F U) := Module.finite_of_finite F
  let : Finite (RowEnd F U) := Finite.of_injective _ MulOpposite.unop_injective
  refine E.unitSection.separate base _ (D.batchMap_injective U w hw) K I hk ?_
  intro J hj hJ k hK
  exact E.extra_le w t _ ⟨I,J,hI,ht,hj,hJ,rfl⟩ (h k hK)

end Corrections

end GI.Position.Batches.Context
