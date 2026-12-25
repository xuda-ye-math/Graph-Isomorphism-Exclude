module

public import GIReduce.Algebra.Finite.Flag
public import GIReduce.Algebra.Finite.RowSpace
public import GITheory.Algebra.Finite.LocalMap

@[expose] public section

/-!
# Flag transport using row lists

The procedure receives the flag as lists of vectors, builds each observation
by intersection and concatenation, and uses row reduction to compare orbit
points. The mathematical flag and its properties enter only in the proofs.
-/

namespace GI.FiniteAlgebra.Transport.RowSpace

open InvariantFlag

variable {K G V X : Type*} [Field K] [DecidableEq K] [Group G] [AddCommGroup V] [Module K V]
  (a : Coordinates K V) (W : ℕ → List V) (rs ts : List V)

def observeRows (i j : ℕ) : List V :=
  intersect a rs (W i) ++ W j

theorem observeRows_length (i j : ℕ) :
    (observeRows a W rs i j).length = rs.length + (W j).length := by
  rw [observeRows, List.length_append, intersect_length]

def comparisons (n : ℕ) : List (RowSpace K V × RowSpace K V) :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1)).map fun j =>
      (ofRows K (observeRows a W rs i (n-j)), ofRows K (observeRows a W ts i (n-j)))

variable {ρ : LinearRight K G V} {n d : ℕ} (F : InvariantFlag ρ n d)
  (hW : ∀ i ≤ n, rowSpan K (W i) = F.W i)

include hW in
theorem observeRows_span {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    rowSpan K (observeRows a W rs i j) = F.observe (rowSpan K rs) i j := by
  rw [observeRows, rowSpan_append, intersect_span, hW i hi, hW j hj]
  rfl

include hW in
theorem comparisons_span :
    (comparisons a W rs ts n).map (Prod.map span span) =
      F.table (rowSpan K rs) (rowSpan K ts) (n+1) := by
  let R := fun i => fun j =>
    (ofRows K (observeRows a W rs i (n-j)), ofRows K (observeRows a W ts i (n-j)))
  have h (i : ℕ) (hi : i ≤ n) (k : ℕ) :
      ((List.range k).map (R i)).map (Prod.map span span) =
      F.row (rowSpan K rs) (rowSpan K ts) i k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_append, ih, row]
      simp only [List.map_singleton, R, Prod.map_apply, span_ofRows, cell,
        observeRows_span a W _ F hW hi (Nat.sub_le _ _)]
  suffices ∀ k ≤ n+1, ((List.range k).flatMap (fun i => (List.range (n+1)).map (R i))).map
      (Prod.map span span) = F.table (rowSpan K rs) (rowSpan K ts) k from this _ le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ (n := k), List.flatMap_append, List.flatMap_singleton, List.map_append,
      ih (by omega), h k (by omega), table]

variable [DecidableEq V] [DecidableEq G] [Fintype X] [DecidableEq X]
  (σ : RightAction G X) (xs : List X) (s : List G)

def solve (ρ : LinearRight K G V) (q n d : ℕ) : Option (GeneratorCoset G) :=
  let := equality a
  sequence (action ρ) σ xs (capacity q d) ⟨s,1⟩ (comparisons a W rs ts n)

variable [Finite K] [FiniteDimensional K V] (hσ : Function.Injective σ.toPerm)
  (hx : ∀ x, x ∈ xs) {q : ℕ} (hq : q = Nat.card K)

omit [DecidableEq V] [DecidableEq G] in
include hW in
theorem comparisons_local :
    Local (action ρ) (capacity (Nat.card K) d) (listGroup s) (comparisons a W rs ts n) := by
  apply local_pullback _ ρ.subspaces span span_injective (translate_span ρ)
  rw [comparisons_span a W rs ts F hW]
  exact F.table_local _ _ _ le_rfl

include hW hσ hx hq

theorem solve_correct :
    answers (solve a W rs ts σ xs s ρ q n d) =
      {g | g ∈ listGroup s ∧ ρ.subspaces.act (rowSpan K rs) g = rowSpan K ts} := by
  subst q
  let := equality a
  ext g
  rw [solve, sequence_correct (action ρ) σ xs (capacity (Nat.card K) d) hσ hx ⟨s,1⟩
    (comparisons a W rs ts n) (comparisons_local a W rs ts F hW s),
    hits_pullback (action ρ) ρ.subspaces span span_injective (translate_span ρ),
    comparisons_span a W rs ts F hW, F.table_hits]
  change g ∈ RightSet (listGroup s) 1 ∧ _ ↔ _
  rw [mem_rightSet, inv_one, mul_one]
  rfl

theorem solve_length {c : GeneratorCoset G} (hc : solve a W rs ts σ xs s ρ q n d = some c) :
    c.generators.length ≤ max s.length (Nat.card X * Nat.card X) := by
  subst q
  let := equality a
  exact sequence_length (action ρ) σ xs (capacity (Nat.card K) d) hσ hx ⟨s,1⟩
    (comparisons a W rs ts n) (comparisons_local a W rs ts F hW s) c hc

end GI.FiniteAlgebra.Transport.RowSpace
