module

public import GIReduce.LogSquared.Positions.TreeSuccess

@[expose] public section

/-!
# Recovering the complete label set after a successful preliminary match
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y} [K.Normal] (q : Success R K x y)

def Success.reduced : Set (sourceGroup R K x) :=
  {h | h.val ∈ mixedSet R.action C x q.target}

theorem Success.restore_set :
    (fun h => (sourceGroup R K x).subtype h * q.tail) '' q.reduced =
      mixedSet R.action C x y := by
  ext g
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact (shifted R x y q.tail q.unit h.val).mpr hh
  · intro hg
    have he := necessary R K x y hg
    rw [fiber_coset R _ _ (t := q.tail) ⟨q.unit,q.carries⟩] at he
    refine ⟨⟨g*q.tail⁻¹,he⟩,(shifted R x y q.tail q.unit (g*q.tail⁻¹)).mp ?_,
      inv_mul_cancel_right _ _⟩
    rwa [inv_mul_cancel_right]

variable [Finite S]

def Success.restore (r : Stack.Reply q.reduced) :
    Stack.Reply (mixedSet R.action C x y) where
  answer := Dispatch.Result.shift (sourceGroup R K x).subtype q.tail r.answer
  sound := by rw [Dispatch.Result.shift_exact,r.sound,q.restore_set]
  short := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [List.length_map]
    exact (r.short v hv).trans (Subgroup.card_le_card_group _)

def Step.solve (t : Step R K x y)
    (next : ∀ q : Success R K x y, Stack.Reply q.reduced) :
    Stack.Reply (mixedSet R.action C x y) :=
  match t with
  | .reject he => ⟨none,he.symm,by simp [BudgetTest.Short]⟩
  | .accept z => z.restore (next z)

end Batch

end Mixed
end GI.LogSquared.Positions
end

