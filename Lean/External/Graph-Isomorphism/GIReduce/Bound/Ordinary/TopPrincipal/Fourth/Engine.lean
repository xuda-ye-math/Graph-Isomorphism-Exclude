module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adjust

@[expose] public section

/-!
# Assembling a table from local coordinate procedures

Each cell is computed on the original cover with no external requests.
The whole table uses at most the square of the label count in local
calls. All entries are compressed before submission.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

structure Cell (N : Frame.{0,0} p P d) (S : Set N.G) (budget : ℕ) where
  reply : N.Clipped
  exact : answers reply.data = S
  work : ℕ
  bound : work ≤ budget

structure Engine (N : Frame.{0,0} p P d) (budget : ℕ) where
  chart : Chart N
  setup : ℕ
  limit : setup ≤ budget
  solve : ∀ (x : N.VectorPair) i j, Cell N (chart.entries x i j) budget

namespace Engine

variable (E : Engine N b) (x : N.VectorPair)

def matrix (i j : Fin E.chart.count) := (E.solve x i j).reply.data

theorem matrix_exact : Tables.entries (E.matrix x) = E.chart.entries x :=
  funext fun i => funext fun j => (E.solve x i j).exact

def input : Tables.Input N.G where
  rows := E.chart.count
  action := E.chart.labels
  cell := E.matrix x
  compatible := by rw [E.matrix_exact]; exact E.chart.compatible x

theorem solutions : (E.input x).solutions = Matches E.chart.labels (E.chart.entries x) := by
  change Matches E.chart.labels (Tables.entries (E.matrix x)) = _
  rw [E.matrix_exact]

theorem short (i j : Fin (E.input x).rows) (z : GeneratorCoset N.G)
    (h : (E.input x).cell i j = some z) : z.generators.length ≤ Nat.card P * Nat.card P :=
  (E.solve x i j).reply.short _ h

theorem correct [DecidableEq P] (hs : N.action.Simple) (a : N.Raw)
    (ha : (E.input x).Good (Fintype.card P) a) : x.Good (finish hs x a) := by
  have he : answers a = Matches E.chart.labels (E.chart.entries x) := ha.1.trans (E.solutions x)
  exact finish_good hs x a ((E.chart.includes x).trans he.ge)
    (he.le.trans (E.chart.projective x)) ha.2

def calls := E.chart.count ^ 2

theorem calls_bound : E.calls ≤ N.dimension^(132*2) :=
  (Nat.pow_le_pow_left E.chart.small 2).trans_eq (pow_mul N.dimension 132 2).symm

def entryWork := ∑ i, ∑ j, (E.solve x i j).work

theorem entryWork_bound : E.entryWork x ≤ E.calls * b := by
  apply le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => (E.solve x i j).bound)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,calls,sq,mul_assoc,le_refl]

end Engine
end GI.Vector.Affine.Frame.Coordinate
