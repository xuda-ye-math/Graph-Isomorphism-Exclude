module

public import GIReduce.Position.Budget.CellPrices
public import GIReduce.Position.Batches.Mixed.Outer

@[expose] public section

/-!
# Saving the vector cells

The column tag determines the target space of the auxiliary service.
The recursive question always refers to its source row. The tags carry
no extra mathematical promises.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open Coupling

open Tables GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (hc : A.LocalCommutes D)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (x y : V) [Finite G] [Finite L]
  (ℓ : X → ℕ) (hℓ : ∀ u, Nat.card (A.locals (A.color u)) ≤ 2^ℓ u)

abbrev Raw (i : p.Index) :=
  A.ambient ⊕ VectorQuestion p D x i ⊕
    Pair (D.batchGroup (A.batch (p.atRow i)) (D.orbitSpan (A.complement (p.atRow i)) x) ×
      A.retainedGroup η p i) ⊕ Pair A.ambient

abbrev Tagged (i : p.Index) := p.Index × Raw p D x i

abbrev Column (i : p.Index) (q : Tagged p D x i) :=
  Presentation.VectorCellReply p D hc cover x y i q.1 q.2

abbrev Answers := Grid.Tagged (Column p D hc cover x y)

def entry (i j : p.Index) : Query (Column p D hc cover x y i) (Tables.Subset.Result L) :=
  (R.vectorCell p D hc cover e a b x y i j ℓ hℓ).substitute
    fun q => Query.request (j,q)

def saved : Query (Answers p D hc cover x y) (Tables.Subset.Cells L p.Index) :=
  Grid.grid (List.finRange _) (entry R p D hc cover e a b x y ℓ hℓ)

def pick (i : p.Index) (q : Tagged p D x i) : Option (VectorQuestion p D x i) :=
  Stages.vectorPick q.2

variable (f : ∀ q, Answers p D hc cover x y q)

theorem saved_exact (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t) (i j : p.Index) :
    answers ((saved R p D hc cover e a b x y ℓ hℓ).run f i j) =
      (A.batchFamily η p D hc t cover).cell x y (R.corrections D e a b x) η (p.atRow i) (p.atRow j) := by
  rw [saved,Grid.read _ _ _ _ _ (List.mem_finRange i) (List.mem_finRange j),entry]
  erw [Query.run_substitute]
  exact R.vectorCell_exact p D hc cover e a b x y i j ℓ hℓ _ (hB _ (p.atRow_mem i)) hp

variable (sc : Scales) (hd : ∀ B ∈ p.points, Nat.card B ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2)

include hd ht in
theorem saved_children {k : ℕ} (h : ∀ B ∈ p.points, Presentation.calls sc B.card ≤ k) :
    (((saved R p D hc cover e a b x y ℓ hℓ).requests f).filterMap (Grid.collect (pick p D x))).length ≤
      p.points.length^2*k := by
  have hu (i j : p.Index) :
      ((((entry R p D hc cover e a b x y ℓ hℓ i j).requests (Grid.row f i)).filterMap (pick p D x i))).length ≤ k := by
    erw [entry,Query.requests_substitute]
    simp only [Query.requests_request,← List.map_eq_flatMap,List.filterMap_map]
    exact (R.vectorCell_prices p D hc cover e a b x y i j ℓ hℓ (fun q => f ⟨i,j,q⟩)
      sc (hd _ (p.atRow_mem i)) ht).2.1.trans (h _ (p.atRow_mem i))
  have he := Grid.selected (List.finRange p.points.length)
    (entry R p D hc cover e a b x y ℓ hℓ) f (pick p D x) hu
  rw [List.length_finRange] at he
  exact he

include hd ht in
theorem saved_count {k : ℕ} (h : ∀ B ∈ p.points, Presentation.combined sc B ℓ ≤ k) :
    ((saved R p D hc cover e a b x y ℓ hℓ).requests f).length ≤ p.points.length^2*k := by
  have hu (i j : p.Index) :
      ((entry R p D hc cover e a b x y ℓ hℓ i j).requests (Grid.row f i)).length ≤ k := by
    erw [entry,Query.requests_substitute]
    simp only [Query.requests_request,← List.map_eq_flatMap,List.length_map]
    exact (R.vectorCell_count p D hc cover e a b x y i j ℓ hℓ (fun q => f ⟨i,j,q⟩)
      sc (hd _ (p.atRow_mem i)) ht).trans (h _ (p.atRow_mem i))
  have he := Grid.count (List.finRange p.points.length) (entry R p D hc cover e a b x y ℓ hℓ) f hu
  rw [List.length_finRange] at he
  exact he

end GI.Position.Batches.Mixed.Vector
