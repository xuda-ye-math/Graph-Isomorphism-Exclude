module

public import GIReduce.Position.Budget.Vector

@[expose] public section

/-!
# Separate recursive and intersection counts in the issued trace
-/

namespace GI.Position.Batches.Stages

variable {Q R S : Type*} {A : Q → Type*} {B : R → Type*} {C : S → Type*}
  {α β γ : Type*} (f : ∀ q, Reply A B C q) (p : Query A α)
  (m : α → Query B β) (n : β → Query C γ)

def recursive : Q ⊕ R ⊕ S → Bool
  | .inl _ => true
  | .inr _ => false

theorem classified :
    let log := (chain p m n).requests f
    (log.filter recursive).length = (p.requests (first f)).length ∧
    (log.filter (fun z => !recursive z)).length =
      ((m (p.run (first f))).requests (middle f)).length +
      ((n ((m (p.run (first f))).run (middle f))).requests (last f)).length := by
  simp only [chain_requests,List.filter_append,List.filter_map,Function.comp_def,recursive,
    Bool.not_true,Bool.not_false,List.filter_true,List.filter_false,List.map_nil,
    List.append_nil,List.nil_append,List.length_map,List.length_append, and_self]

end GI.Position.Batches.Stages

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

variable (f : ∀ p, A.VectorReply x ψ p) [Finite H]
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hl in
theorem vector_prices (sc : Scales) (hd : Nat.card B ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2) :
    let log := ((A.vector x E η r ψ hb hw hy dom gs b hg hs q m₀ z).requests f)
    (log.filter Stages.recursive).length ≤ 2^(vectorConstant * sc.r^4) ∧
    (log.filter (fun q => !Stages.recursive q)).length ≤ 2^(24*Fintype.card B+9) + 1 := by
  have hn := (Tables.Subset.points_length dom).trans Nat.card_eq_fintype_card.symm
  unfold vector
  constructor
  · rw [(Stages.classified _ _ _ _).1]
    exact (E B).gatherOver_vector _ _ _ _ _ _ _ _ _ _ dom.full hn hl sc hd ht
  · rw [(Stages.classified _ _ _ _).2]
    exact Nat.add_le_add ((E B).finish_count _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (A.joinProduct_count _ _ _ _ _ _ _ _ _ _)

end GI.Position.Batches.Family
