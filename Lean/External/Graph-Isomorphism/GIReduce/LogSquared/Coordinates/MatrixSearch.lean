module

public import GIReduce.LogSquared.Coordinates.MatrixRead
public import GIReduce.LogSquared.Coordinates.SlotPivots
public import GIReduce.LogSquared.Coordinates.TensorIndex

@[expose] public section

/-! # The exact fourth-power search in the displayed primal and dual bases -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module

namespace MatrixSearch

variable {H A J E V : Type} [Group H] [Group J] [Fintype A] [MulAction H A]
    [Field E] [AddCommGroup V] [Module E V]
    {n : ℕ} (b : Basis (Fin n) E V) (ρ : H →* (V ≃ₗ[E] V))
    (Q : ProjectiveRight E J V) (table : List H) (l : List A) (gens : List J)

def labels (l : List A) (h : ℕ) := tuples l (searchLength (Fintype.card A) h)

def result [DecidableEq A] [DecidableEq E] [FiniteDimensional E V] :=
  unpair (fixedList (squareAction (squareAction ρ)) (dualAction (squareRight (squareRight Q)))
    table (labels l (finrank E V)) (products_span (products_span (SlotFrame.spanning b)))
    ((dualProducts (List.ofFn b.dualBasis)).map (pairing E V)) gens
    ((finrank E V) ^ (768 + 8 * GI.CFSG.Scale.outerPower)))

structure Bound (μ : H →* J) : Prop where
  align : ∀ g, Align Q μ g (ρ g)
  spans : SearchSpans ρ A
  full : ∀ g, g ∈ table
  all : ∀ x, x ∈ l
  positive : 0 < finrank E V
  index : μ.range.index ≤ (finrank E V) ^ (8 * GI.CFSG.Scale.outerPower)

variable {ρ Q table l} {μ : H →* J}

theorem Bound.limit (w : Bound ρ Q table l μ) :
    μ.range.index * Fintype.card (Tuples A (finrank E V)) ≤
      (finrank E V) ^ (768 + 8 * GI.CFSG.Scale.outerPower) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul (search_volume _ w.positive) w.index

theorem products_eq : products E (products E (List.ofFn b)) =
    List.ofFn (TensorIndex.square (TensorIndex.square b)) := by
  rw [TensorIndex.list,TensorIndex.list]

end MatrixSearch

end GI.LogSquared.Coordinates.Native
end
