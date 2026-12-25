module

public import GIReduce.Auxiliary.SingleExponential.Input
public import GITheory.Auxiliary.SingleExponential.Recursion.Measure

@[expose] public section

/-!
# Base-field dimensions of two-correction requests

The multiplier for an extension is its degree over the initial field.
The normalizer receives the full dimension over that field.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.PairInput

open GI.Position Module

variable {F A B V : Type*} {G X : Type} [Field F] [Group G] [AddCommGroup V]
  [Module F V] [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
  [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
  [DecidableEq G] [Fintype X] [DecidableEq X]
  (q : PairInput F G X V A B) (F₀ : Type*) [Field F₀] [Algebra F₀ F] [Module.Finite F₀ F]
  (hn : 0 < q.n)

def readField := q.read (finrank F₀ F) (by exact finrank_pos) hn

theorem dimension [Module F₀ V] [IsScalarTower F₀ F V] :
    (q.readField F₀ hn).M = finrank F₀ V := by
  change q.n * finrank F₀ F = _
  rw [Nat.mul_comm, ← Recursion.Field.charge (K := F) (V := V), finrank_eq_card_basis q.b,
    Fintype.card_fin]

theorem original : (q.readField F hn).M = q.n := by
  rw [dimension,finrank_eq_card_basis q.b,Fintype.card_fin]

theorem translated (K : Subgroup G) (z : G) :
    (fun g : K => g.val * z) '' (q.P.pull K.subtype).solutions q.source
      ((q.P.D.action.act z).symm q.target) = (q.readField F₀ hn).target K z :=
  q.restore _ _ _ _ _

end GI.Auxiliary.SingleExponential.PairInput
