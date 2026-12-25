module

public import GIReduce.Position.Budget.Finish
public import GIReduce.Position.Batches.Assembly
public import GIReduce.Position.Batches.Stages

@[expose] public section

/-!
# An aligned vector branch

First solve the recursive vector questions on the actual complement,
then run the three-subset solver, and finally intersect once with the
original group to restore the coupling. The batch group is supplied
by generators. The branch does not loop over the whole group.
-/

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra.Transport WreathAction Coupling BudgetTest

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [Fintype X] [DecidableEq G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} {d : Cˣ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (r : H → L)
  {B B' : Finset X} (ψ : T →* A.Y B) (hb : B ∈ A.batches)
  (hw : Function.Injective w) (hy : A.Y B ≤ (slots w).lock B)
  (dom : Tables.Subset.Domain B) (gs : List (A.Eligible x B)) (b : List T)
  (hg : listGroup gs = ⊤) (hs : listGroup b = ⊤) (q : GeneratorCoset L)
  (m₀ : withinBatch w B) (z : A.space x B)

abbrev VectorReply :=
  Stages.Reply (Child.Over (F := F) (V := A.space x B) ψ)
    (Pair.Reply (H := A.Eligible x B × T)) (Pair.Reply (H := H))

def vector : Query (A.VectorReply x ψ) (Option (GeneratorCoset L)) :=
  Stages.chain
    ((E B).gatherOver (trim w B) t dom.points gs (A.source x B) z rfl (A.commutes B hb) ψ)
    (fun a => (E B).finish (trim w B) t dom gs (A.source x B) z rfl (A.commutes B hb) ψ a b hg hs)
    (A.joinProduct x η r ψ q m₀ hw hy)

variable (f : ∀ p, A.VectorReply x ψ p) [Finite H]
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hl in
theorem vector_count :
    ((A.vector x E η r ψ hb hw hy dom gs b hg hs q m₀ z).requests f).length ≤
      2^charge (Nat.card B) t + (2^(24*Fintype.card B+9) + 1) := by
  have hn := (Tables.Subset.points_length dom).trans Nat.card_eq_fintype_card.symm
  rw [vector]
  apply Stages.chain_count
  · exact (E B).gatherOver_count _ _ _ _ _ _ _ _ _ _ dom.full hn hl
  · intro a
    exact (E B).finish_count _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro c
    exact A.joinProduct_count _ _ _ _ _ _ _ _ _ _

include hl in
theorem vector_correct
    (hz : (A.space x B).map (D.move (m₀.val * η q.rep) d).toLinearMap = A.space y B')
    (hr : Function.LeftInverse r η) (h : A.Split η ψ q B') (hA : A.scheme = .budget)
    {I : Finset B} (hI : I.Nonempty) (ht : I.card ≤ t) :
    answers ((A.vector x E η r ψ hb hw hy dom gs b hg hs q m₀ (A.goal x y η q m₀ hz)).run f) =
      q.solutions ∩ A.cell x y E η B B' := by
  rw [vector,Stages.chain_run]
  apply A.joinProduct_correct x y E η r ψ q m₀ hz (Stages.last f) hr hb h hw hy
  intro g v
  rw [success,hA]
  exact (E B).finish_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hl (Stages.middle f) hI ht g v

end GI.Position.Batches.Family
