module

public import GIReduce.Position.Batches.Ordinary

@[expose] public section

/-!
# The ordinary branch with an alignment scan

Use the same list of batch elements to find an alignment and generate
the eligible subgroup. A failed alignment issues no questions. Every
other branch uses a bounded number of recursive children, independently
of the number of eligible elements.
-/

noncomputable section

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport WreathAction Coupling BudgetTest Module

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
  (q : GeneratorCoset L)

def ordinaryScan : Query (A.OrdinaryReply x ψ) (Option (GeneratorCoset L)) :=
  match h : D.firstAlignment e a b rs ts ms (η q.rep) with
  | none => .done none
  | some (l,_u) =>
    let hz := D.firstAlignment_some e a b rs ts ms (η q.rep) hr ht h
    A.ordinary x E η r ψ hb xs (D.listEligible e a b rs ms hr) q l (A.goal x y η q l hz)

variable (f : ∀ p, A.OrdinaryReply x ψ p)
  [Finite H] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card B)
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hx hn hl in
theorem ordinaryScan_correct (hi : Function.LeftInverse r η) (h : A.Split η ψ q B')
    (hm : ∀ l, l ∈ ms) (hA : A.scheme = .budget) (hB : B.Nonempty) (hp : 0 < t) :
    answers ((A.ordinaryScan x y E η r ψ hb xs e a b rs ts ms hr ht q).run f) =
      q.solutions ∩ A.cell x y E η B B' := by
  rw [ordinaryScan]
  split
  next h₀ => exact (A.scan_failure x y E η ψ q h e a b rs ts ms hm hr ht h₀).symm
  next l u h₀ =>
    have hz := D.firstAlignment_some e a b rs ts ms (η q.rep) hr ht h₀
    obtain ⟨i,hj⟩ := hB
    exact A.ordinary_correct x y E η r ψ hb xs _ q l f hx hn hl hz hi h
      (D.listEligible_complete e a b rs ms hr hm) hA (Finset.singleton_nonempty (⟨i,hj⟩ : B))
      (by rw [Finset.card_singleton]; exact hp)

include hx hn hl in
theorem ordinaryScan_count :
    ((A.ordinaryScan x y E η r ψ hb xs e a b rs ts ms hr ht q).requests f).length ≤
      2^charge (Nat.card B) t + ms.length * (2^rowLog (Nat.card B) t + 1) := by
  rw [ordinaryScan]
  split
  · exact Nat.zero_le _
  next l u h₀ =>
    have hz := D.firstAlignment_some e a b rs ts ms (η q.rep) hr ht h₀
    refine (A.ordinary_count x E η r ψ hb xs (D.listEligible e a b rs ms hr) q l
      (A.goal x y η q l hz) f hx hn hl).trans (Nat.add_le_add_left ?_ _)
    have hs := rows_length xs t
    rw [hn] at hs
    rw [Nat.mul_add,Nat.mul_one]
    have h₀ := D.listEligible_length e a b rs ms hr
    exact Nat.add_le_add (Nat.mul_le_mul h₀ ((Nat.sub_le _ _).trans hs)) h₀

end GI.Position.Batches.Family
