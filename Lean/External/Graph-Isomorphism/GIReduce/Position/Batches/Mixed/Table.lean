module

public import GIReduce.Position.Batches.Mixed.Entry
public import GIReduce.Position.Batches.Mixed.Grid

@[expose] public section

/-!
# The complete table from a mixed presentation

Each source uses its full complementary cyclic space and its own
projected subgroup. The table returns all cells, including the empty
cells between different orbits. The recursive count sees only vector
requests, even when the enumeration of a batch is much larger.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra.Transport Module BudgetTest Coupling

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
  (x y : V)

abbrev VectorQuestion (i : p.Index) :=
  Child F (A.complement (p.atRow i)) (D.orbitSpan (A.complement (p.atRow i)) x)

abbrev RowQuestion (i : p.Index) :=
  VectorQuestion p D x i ⊕ Pair (A.retainedGroup η p i) ⊕ Pair A.ambient

abbrev MatrixReply := Grid.Tagged (fun i => A.cellReply η p i D hc t cover x)

def childRequest (q : Σ i, RowQuestion p D x i) : Option (Σ i, VectorQuestion p D x i) :=
  Grid.collect (fun _ => Sum.getLeft?) q

namespace Presentation

def table : Query (MatrixReply p D hc cover x) (Tables.Subset.Cells L p.Index) :=
  Grid.grid (List.finRange _) (R.entry p D hc cover e a b x y)

variable [Finite G] [Finite L] (f : ∀ q, MatrixReply p D hc cover x q)

theorem table_exact (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t) (i j : p.Index) :
    answers ((R.table p D hc cover e a b x y).run f i j) =
      (A.batchFamily η p D hc t cover).cell x y (R.corrections D e a b x) η
        (p.atRow i) (p.atRow j) := by
  rw [table,Grid.read _ _ _ _ _ (List.mem_finRange i) (List.mem_finRange j)]
  exact R.entry_exact _ _ _ _ _ _ _ _ _ _ _ _ (hB _ (p.atRow_mem i)) hp

theorem table_children {k : ℕ} (h : ∀ B ∈ p.points, children B.card t ≤ k) :
    (((R.table p D hc cover e a b x y).requests f).filterMap
      (childRequest p D x)).length ≤ p.points.length^2*k := by
  have he := Grid.selected (List.finRange p.points.length) (R.entry p D hc cover e a b x y) f
    (Y := VectorQuestion p D x) (fun _ => Sum.getLeft?) (k := k)
    (fun i j => (R.entry_children p D hc cover e a b x y i j (Grid.row f i)).trans
      (h _ (p.atRow_mem i)))
  rw [List.length_finRange] at he
  exact he

theorem table_count {k : ℕ} (h : ∀ B ∈ p.points, requests B.card t ≤ k) :
    ((R.table p D hc cover e a b x y).requests f).length ≤ p.points.length^2*k := by
  have he := Grid.count (List.finRange p.points.length) (R.entry p D hc cover e a b x y) f
    (k := k) (fun i j => (R.entry_count p D hc cover e a b x y i j (Grid.row f i)).trans
      (h _ (p.atRow_mem i)))
  rw [List.length_finRange] at he
  exact he

end Presentation
end GI.Position.Batches.Mixed
