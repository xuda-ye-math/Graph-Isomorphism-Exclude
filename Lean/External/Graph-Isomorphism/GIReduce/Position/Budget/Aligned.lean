module

public import GIReduce.Position.Budget.Prepare
public import GIReduce.Position.Budget.Trace

@[expose] public section

/-!
# Using a complete span answer exactly once

An empty answer ends the branch immediately. Otherwise the algorithm
runs a single independent product, regardless of how many auxiliary
cosets were examined to obtain the span answer.
-/

noncomputable section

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
  (dom : Tables.Subset.Domain B) (bs : List T) (hs : listGroup bs = ⊤)
  [DecidableEq F] {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (e : Module.Basis (Fin k) (ZMod p) F) (a : Module.Basis (Fin m) F C)
  (b : Module.Basis (Fin n) F V) (rs ts : List V)
  (hr : GI.FiniteAlgebra.rowSpan F rs = A.space x B) (ht : GI.FiniteAlgebra.rowSpan F ts = A.space y B')
  (q : GeneratorCoset L)
  (ans : Option (GeneratorCoset (withinBatch w B)))
  (ha : answers ans = D.alignSet (withinBatch w B) (A.space x B) (A.space y B') (η q.rep))

def useSpan : Query (A.VectorReply x ψ) (Option (GeneratorCoset L)) :=
  match ans with
  | none => .done none
  | some c =>
    let hz := D.alignUnit_correct _ _ _ _ c ha e a b rs ts hr ht
    A.vector x E η r ψ hb hw hy dom (D.eligibleGens _ _ _ _ c ha) bs
      (D.eligibleGens_top _ _ _ _ c ha) hs q c.rep (A.goal x y η q c.rep hz)

variable (f : ∀ u, A.VectorReply x ψ u) [Finite H]
  (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hl in
theorem useSpan_correct
    (hi : Function.LeftInverse r η) (h : A.Split η ψ q B') (hA : A.scheme = .budget)
    (hB : B.Nonempty) (hp : 0 < t) :
    answers ((A.useSpan x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q ans ha).run f) =
      q.solutions ∩ A.cell x y E η B B' := by
  cases ans with
  | none =>
    refine (A.no_alignment x y E η ψ q h ?_).symm
    intro g hg
    have he : g ∈ D.alignSet (withinBatch w B) (A.space x B) (A.space y B') (η q.rep) := hg
    rw [← ha] at he
    exact he
  | some c =>
    obtain ⟨i,hj⟩ := hB
    exact A.vector_correct x y E η r ψ hb hw hy dom (D.eligibleGens _ _ _ _ c ha) bs
      (D.eligibleGens_top _ _ _ _ c ha) hs q c.rep f hl
      (D.alignUnit_correct _ _ _ _ c ha e a b rs ts hr ht) hi h hA
      (Finset.singleton_nonempty (⟨i,hj⟩ : B)) (by rw [Finset.card_singleton]; exact hp)

include hl in
theorem useSpan_prices (sc : Scales) (hd : Nat.card B ≤ sc.d^10) (ht' : t ≤ 100000*sc.r^2) :
    let log := (A.useSpan x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q ans ha).requests f
    (log.filter Stages.recursive).length ≤ 2^(vectorConstant * sc.r^4) ∧
    (log.filter (fun z => !Stages.recursive z)).length ≤ 2^(24*Fintype.card B+9) + 1 := by
  cases ans with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some c =>
    have hz := D.alignUnit_correct _ _ _ _ c ha e a b rs ts hr ht
    exact A.vector_prices x E η r ψ hb hw hy dom (D.eligibleGens _ _ _ _ c ha) bs
      (D.eligibleGens_top _ _ _ _ c ha) hs q c.rep (A.goal x y η q c.rep hz) f hl sc hd ht'

end GI.Position.Batches.Family
