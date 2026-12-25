module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Fixed

@[expose] public section

/-!
# Orbit traversal fees and stabilizer assembly

Each breadth first round pays for all expanded words and every
pairwise label comparison during pruning. Two traversals allow
independent generation of the mover and the stabilizer. The final
translation uses one pass over the compressed output.
-/

namespace GI.Vector.Affine.Frame.Coordinate.Chart

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d b c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (C : Chart N) (i : Fin C.count)

def width := C.count * (1 + 2*N.gens.length)

def rounds : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let n := (Sift.expand N.gens (Sift.stages C.labels i N.gens k)).length
    rounds k + (n + n*n)

theorem rounds_le (k : ℕ) : C.rounds i k ≤ k * (C.width + C.width*C.width) := by
  induction k with
  | zero => rw [rounds,zero_mul]
  | succ k ih =>
    rw [rounds,Nat.succ_mul]
    have hn : (Sift.expand N.gens (Sift.stages C.labels i N.gens k)).length ≤ C.width := by
      rw [Sift.expand_length,← Sift.reached_card]
      apply Nat.mul_le_mul_right
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    exact Nat.add_le_add ih (Nat.add_le_add hn (Nat.mul_le_mul hn hn))

def traversal :=
  2 * C.rounds i C.count + C.count +
    (Sift.stabilizerList C.labels i N.gens).length * (C.count + 1) + (Fintype.card P^2 + 1)

def allowance :=
  2 * (C.count * (C.width + C.width*C.width)) + C.count +
    C.width * (C.count + 1) + (Fintype.card P^2 + 1)

theorem traversal_le : C.traversal i ≤ C.allowance := by
  have hs := Sift.stabilizerList_length C.labels i N.gens
  rw [Fintype.card_fin] at hs
  have hw := hs.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (C.rounds_le i C.count)) le_rfl)
    (Nat.mul_le_mul_right _ hw)) le_rfl

structure Plan (N : Frame.{0,0} p P d) (budget : ℕ) where
  chart : Chart N
  setup : ℕ
  limit : setup ≤ budget
  localSolve : ∀ y i, chart.Local y i budget

namespace Plan

variable (A : Plan N b) (h : b + A.chart.allowance ≤ c)
    (x : N.VectorPair) (i j : Fin A.chart.count)

def cell : Cell N (A.chart.entries x i j) c :=
  let z := A.chart.solve x i j A.localSolve
  ⟨z.reply,z.exact,z.work + A.chart.traversal i,
    (Nat.add_le_add z.bound (A.chart.traversal_le i)).trans h⟩

def engine : Engine N c where
  chart := A.chart
  setup := A.setup
  limit := A.limit.trans ((Nat.le_add_right _ _).trans h)
  solve := A.cell h

end Plan
end GI.Vector.Affine.Frame.Coordinate.Chart
