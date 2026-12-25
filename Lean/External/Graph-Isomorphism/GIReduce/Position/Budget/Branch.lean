module

public import GIReduce.Position.Budget.Aligned
public import GIReduce.Position.Budget.SpanPlan
public import GIReduce.Position.Batches.Mixed.Link

@[expose] public section

/-!
# From a span solver on a subgroup to a vector branch

The types of the auxiliary, recursive and intersection requests are
disjoint. Only a single invocation of the second stage follows the full
list of auxiliary requests, including when the alignment failed.
-/

noncomputable section

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra.Transport WreathAction Coupling BudgetTest

universe v

variable {F V C : Type*} {H L T : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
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
  (K : Subgroup H) (hk : K ≤ withinBatch w B)
  (test : List (withinBatch w B) → withinBatch w B → Bool) (ok : MembershipSpec test)
  (member : withinBatch w B → Bool)
  (hm : ∀ g, member g ↔ g ∈ K.comap (withinBatch w B).subtype)
  (s : List (withinBatch w B)) (cap : ℕ) [Finite H] (hgen : listGroup s = ⊤)
  (hi : (K.comap (withinBatch w B).subtype).index ≤ cap)

open Mixed

abbrev BranchReply (B' : Finset X) :=
  Both (D.SpanReply K (A.space x B) (A.space y B')) (A.VectorReply x ψ)

def vectorBranch : Query (A.BranchReply x y ψ K B') (Option (GeneratorCoset L)) :=
  link (D.auxiliary _ (A.space x B) (A.space y B') (η q.rep) K hk test ok member hm s cap hgen hi)
    (fun c => A.useSpan x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q c.answer c.sound)

variable (f : ∀ u, A.BranchReply x y ψ K B' u) (hl : ∀ i, Nat.card (localMap (trim w B) i).range ≤ 2^t)

include hl in
theorem vectorBranch_exact (hinv : Function.LeftInverse r η) (h : A.Split η ψ q B')
    (hA : A.scheme = .budget) (hB : B.Nonempty) (hp : 0 < t) :
    answers ((A.vectorBranch x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q K hk test ok member hm s cap hgen hi).run f) =
      q.solutions ∩ A.cell x y E η B B' := by
  rw [vectorBranch,link_run]
  exact A.useSpan_correct x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q _ _
    (second f) hl hinv h hA hB hp

include hl in
theorem vectorBranch_prices (sc : Scales) (hd : Nat.card B ≤ sc.d^10) (ht' : t ≤ 100000*sc.r^2) :
    let log := (A.vectorBranch x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q K hk test ok member hm s cap hgen hi).requests f
    (log.filterMap Sum.getLeft?).length ≤ cap ∧
    ((log.filterMap Sum.getRight?).filter Stages.recursive).length ≤ 2^(vectorConstant * sc.r^4) ∧
    ((log.filterMap Sum.getRight?).filter (fun z => !Stages.recursive z)).length ≤ 2^(24*Fintype.card B+9) + 1 := by
  simp only [vectorBranch,link_trace,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.getLeft?,Sum.getRight?,List.filterMap_some,List.filterMap_none,List.append_nil,List.nil_append]
  refine ⟨D.auxiliary_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ (first f),?_⟩
  exact A.useSpan_prices x y E η r ψ hb hw hy dom bs hs e a b rs ts hr ht q _ _
    (second f) hl sc hd ht'

end GI.Position.Batches.Family
