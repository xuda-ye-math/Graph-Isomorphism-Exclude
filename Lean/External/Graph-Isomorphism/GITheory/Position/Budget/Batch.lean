module

public import GITheory.Position.Batches.Scheme
public import GITheory.Position.Budget.Price

@[expose] public section

/-!
# Exact agreement between the row list and the batch tests

The list may contain the same row more than once. Membership in the
extra algebra is equivalent to passing every listed test.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest WreathAction

universe u v

variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ)
  (xs : List X) (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card X)

include hx hn

theorem budget_list (L : Subgroup (D.batchGroup M U)) :
    L ∈ tests w t .budget ↔ ∃ r ∈ rows xs t, kernel (D.batchMap U w) r = L := by
  simp only [mem_rows xs t hx,hn]
  constructor
  · rintro ⟨I,hI,hcard,J,K,hj,hk,rfl⟩
    exact ⟨(I,J,K),⟨hI,hcard,hj,hk⟩,rfl⟩
  · rintro ⟨⟨I,J,K⟩,⟨hI,hcard,hj,hk⟩,rfl⟩
    exact ⟨I,hI,hcard,J,K,hj,hk,rfl⟩

theorem mem_budget (a : RowEnd F U) :
    a ∈ E.extraFor w t .budget ↔
      ∀ r ∈ rows xs t, a ∈ E.testAlgebra (kernel (D.batchMap U w) r) := by
  rw [E.mem_extraFor]
  constructor
  · exact fun h r hr => h _ ((budget_list _ t xs hx hn _).mpr ⟨r,hr,rfl⟩)
  · intro h L hL
    obtain ⟨r,hr,rfl⟩ := (budget_list _ t xs hx hn _).mp hL
    exact h r hr

omit hx hn [DecidableEq X] in
theorem restricted_image [Finite M] (i : X) :
    Nat.card (localMap (D.batchMap U w) i).range ≤ Nat.card (localMap w i).range := by
  let ι := Subgroup.inclusion (show D.batchGroup M U ≤ M from inf_le_left)
  have h : (localMap (D.batchMap U w) i).range ≤ (localMap w i).range := by
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨ι s.val,s.property⟩,rfl⟩
  let : Finite (localMap w i).range := Finite.of_surjective _ (localMap w i).rangeRestrict_surjective
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

theorem vector_calls [Finite M] [Finite X] (sc : Scales)
    (hd : Nat.card X ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2)
    (hl : ∀ x, Nat.card (localMap w x).range ≤ 2^t)
    (cost : Row X → Row X → ℕ)
    (hc : ∀ a b, Admissible (Nat.card X) t a → Admissible (Nat.card X) t b →
      cost a b ≤ (kernel (D.batchMap U w) b).index) :
    pairSum xs t cost ≤ 2^(vectorConstant * sc.r^4) := by
  refine (calls xs t hx hn _ (fun i => (restricted_image w i).trans (hl i)) cost hc).trans ?_
  have hs : sc.d ≤ 2^sc.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  exact Nat.pow_le_pow_right (by decide) (vector_price sc.r_pos hs hd ht)

end GI.Position.Batches.Context.Corrections
