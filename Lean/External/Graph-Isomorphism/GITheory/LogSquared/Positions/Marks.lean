module

public import GITheory.LogSquared.Positions.Movement

@[expose] public section

/-!
# Counting independent marks position by position without a common field
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Marks
variable {I : Type} [Fintype I] {E V : I → Type}
    [∀ i, Field (E i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]

def atIndex (l : List (Σ i, V i)) (i : I) : Set (V i) := {v | Sigma.mk i v ∈ l}

def space (E : I → Type) [∀ i, Field (E i)] [∀ i, Module (E i) (V i)]
    (l : List (Σ i, V i)) (i : I) := Submodule.span (E i) (atIndex l i)

omit [Fintype I] [∀ i, AddCommGroup (V i)] in
theorem at_finite (l : List (Σ i, V i)) (i : I) : (atIndex l i).Finite :=
  (List.finite_toSet l).preimage (Function.Injective.injOn (show Function.Injective (Sigma.mk i : V i → Σ j, V j) from sigma_mk_injective))

omit [∀ i, AddCommGroup (V i)] in
theorem distinct (l : List (Σ i, V i)) :
    ∑ i, Nat.card (atIndex l i) ≤ l.length := by
  classical
  let _ : ∀ i, Finite (atIndex l i) := fun i => (at_finite l i).to_subtype
  let f : (Σ i, atIndex l i) → ↥l.toFinset :=
    fun x => ⟨⟨x.1,x.2.val⟩,List.mem_toFinset.mpr x.2.property⟩
  have hi : Function.Injective f := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
    have he : (⟨i,x⟩ : Σ i, V i) = ⟨j,y⟩ := congrArg Subtype.val h
    cases he
    rfl
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma,Nat.card_eq_fintype_card (α := ↥l.toFinset),Fintype.card_coe] at h
  exact h.trans (List.toFinset_card_le l)

theorem budget (l : List (Σ i, V i)) :
    ∑ i, finrank (E i) (space E l i) ≤ l.length := by
  apply le_trans _ (distinct l)
  apply Finset.sum_le_sum
  intro i _
  exact finrank_span_le_ncard (R := E i) (atIndex l i) (at_finite l i)

end Marks

end GI.LogSquared.Positions
end

