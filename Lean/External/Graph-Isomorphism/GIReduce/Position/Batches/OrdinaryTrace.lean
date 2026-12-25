module

public import GIReduce.Position.Batches.OrdinaryScan
public import GIReduce.Position.Batches.Dispatch

@[expose] public section

/-!
# Counting only recursive calls in an ordinary branch

Filtering the request trace by type removes both intersection stages.
This count is independent of the number of elements enumerated locally.
-/

namespace GI.Position.Batches

namespace Stages

variable {Q R S : Type*} {A : Q → Type*} {B : R → Type*} {C : S → Type*}
  {α β γ : Type*} (f : ∀ q, Reply A B C q)

theorem first_requests (p : Query A α) (m : α → Query B β) (n : β → Query C γ) :
    ((chain p m n).requests f).filterMap Sum.getLeft? = p.requests (first f) := by
  have h₁ (l : List R) : (l.map (fun r => (Sum.inr (Sum.inl r) : Q ⊕ R ⊕ S))).filterMap
      Sum.getLeft? = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have h₂ (l : List S) : (l.map (fun s => (Sum.inr (Sum.inr s) : Q ⊕ R ⊕ S))).filterMap
      Sum.getLeft? = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [chain_requests,List.filterMap_append,List.filterMap_append,h₁,h₂,List.append_nil,
    List.append_nil,List.filterMap_map]
  exact List.filterMap_some

variable {L : Type*} [Group L] (qs : List (GeneratorCoset L))
  (solve : GeneratorCoset L → Query (Reply A B C) (Option (GeneratorCoset L)))

theorem assemble_first (k : ℕ) (h : ∀ q ∈ qs,
    (((solve q).requests f).filterMap Sum.getLeft?).length ≤ k) :
    (((assemble qs solve).requests f).filterMap Sum.getLeft?).length ≤ qs.length*k := by
  rw [assemble_requests,List.filterMap_flatMap]
  exact Query.flatMap_length_le _ _ _ h

end Stages

namespace Family

open GI.FiniteAlgebra WreathAction BudgetTest Module

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (r : H → L)
  {B B' : Finset X} (ψ : T →* A.Y B) (hb : B ∈ A.batches)
  (xs : List B) [DecidableEq F] {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (e : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (ms : List (withinBatch w B))
  (hr : rowSpan F rs = A.space x B) (ht : rowSpan F ts = A.space y B')
  (q : GeneratorCoset L) (f : ∀ p, A.OrdinaryReply x ψ p)
  [Finite H] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card B)
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hx hn hl in
theorem ordinaryScan_children :
    (((A.ordinaryScan x y E η r ψ hb xs e a b rs ts ms hr ht q).requests f).filterMap
      Sum.getLeft?).length ≤ 2^charge (Nat.card B) t := by
  rw [ordinaryScan]
  split
  · exact Nat.zero_le _
  · rw [ordinary,Stages.first_requests]
    exact (E B).gatherOver_count _ _ _ _ _ _ _ _ _ _ hx hn hl

end Family
end GI.Position.Batches
