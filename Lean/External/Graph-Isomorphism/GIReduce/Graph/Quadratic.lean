module

public import GIReduce.Graph.Flags
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Exact string request counts for the graph reduction

There are at most twice the input order many components in all. Retaining
their individual sizes in the sum over comparisons gives a quadratic bound
on the total number of requests, including comparisons within each graph.
-/

noncomputable section

namespace GI.Graph

variable {n d : ℕ}

section Counts

variable {I : Type} {B : I → Type} (p : ∀ i, Plan d (B i)) (solver : StringSolver d)

private theorem collect_length_eq_sum (xs : List I) :
    ((collect p xs).requests solver).length =
      (xs.map fun i => ((p i).requests solver).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [collect, Query.requests_bind, Query.requests_bind, Query.requests, List.append_nil,
      List.length_append, ih, List.map_cons, List.sum_cons]

private theorem batch_length_eq_sum [Finite I] :
    ((batch p).requests solver).length =
      ((elements I).map fun i => ((p i).requests solver).length).sum := by
  rw [batch, Query.requests_bind, Query.requests, List.append_nil, collect_length_eq_sum]

private theorem connectedPlan_length {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hd : 2 ≤ d)
    (hG : DegreeBound G d) (hH : DegreeBound H d) (cG : G.Connected) (cH : H.Connected) :
    ((connectedPlan hd hG hH cG cH).requests solver).length =
      if Nat.card V = Nat.card W then 3 * Nat.card V * Nat.card W else 0 := by
  unfold connectedPlan
  split
  · rename_i he
    rw [Query.requests_bind, Query.requests, List.append_nil, batch_length_eq_sum]
    simp only [rootedPlan_count, List.map_const', List.sum_replicate, length_elements,
      smul_eq_mul, he, max_self]
    ring
  · rfl

/-- Exact number of occurrences. Root choices use the second component.
Unequal component orders trigger no string query. -/
def pairCount {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  let xs := elements (Index G H)
  (xs.map fun i => (xs.map fun j =>
    if Nat.card (carrier i) = Nat.card (carrier j)
    then 3 * Nat.card (carrier i) * Nat.card (carrier j) else 0).sum).sum

theorem tablePlan_length {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hd : 2 ≤ d)
    (hG : DegreeBound G d) (hH : DegreeBound H d) :
    ((tablePlan hd hG hH).requests solver).length = pairCount G H := by
  simp only [tablePlan, batch_length_eq_sum, connectedPlan_length, pairCount]

theorem sum_component_sizes {V W : Type} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ((elements (Index G H)).map fun i => Nat.card (carrier i)).sum = Nat.card V + Nat.card W := by
  let := Fintype.ofFinite (Index G H)
  rw [elements, List.map_ofFn, Fin.sum_ofFn]
  calc
    _ = ∑ i : Index G H, Nat.card (carrier i) :=
      Fintype.sum_equiv (Finite.equivFin (Index G H)).symm _ _ (fun _ => rfl)
    _ = Nat.card (Σ i : Index G H, carrier i) := Nat.card_sigma.symm
    _ = Nat.card (V ⊕ W) := Nat.card_congr
      ((Equiv.sumSigmaDistrib carrier).trans
        ((Equiv.sigmaFiberEquiv G.connectedComponentMk).sumCongr
          (Equiv.sigmaFiberEquiv H.connectedComponentMk)))
    _ = _ := Nat.card_sum

/-- Retaining the individual component orders improves the coarse fourth
power bound to a quadratic one. -/
theorem pairCount_bound (G H : SimpleGraph (Fin n)) : pairCount G H ≤ 12 * n ^ 2 := by
  let xs := elements (Index G H)
  let m := fun i : Index G H => Nat.card (carrier i)
  have hsum : (xs.map m).sum = n + n := by simpa [xs, m] using sum_component_sizes G H
  calc
    _ ≤ (xs.map fun i => (xs.map fun j => 3 * m i * m j).sum).sum :=
      List.sum_le_sum fun _ _ => List.sum_le_sum fun _ _ => by split <;> simp [m]
    _ = 3 * (xs.map m).sum * (xs.map m).sum := by
      simp only [List.sum_map_mul_left, List.sum_map_mul_right]
    _ = _ := by rw [hsum]; ring

end Counts

theorem graphPlan_counts (solver : StringSolver (max 5 d)) (G H : SimpleGraph (Fin n))
    (hG : DegreeBound G d) (hH : DegreeBound H d) :
    ((graphPlan G H hG hH).requests solver).length =
      (if n = 0 then 0 else pairCount G H) ∧
    ((graphPlan G H hG hH).requests solver).length ≤ 12 * n ^ 2 := by
  unfold graphPlan
  split
  · exact ⟨rfl, Nat.zero_le _⟩
  · rw [Query.requests_bind, Query.requests, List.append_nil,
      isoPlan, Query.requests_bind, Query.requests, List.append_nil, tablePlan_length]
    exact ⟨rfl, pairCount_bound G H⟩

/-- The quadratic estimate holds for every choice of complete stabilizers. -/
theorem graphPlan_quadratic (solver : StringSolver (max 5 d)) (G H : SimpleGraph (Fin n))
    (hG : DegreeBound G d) (hH : DegreeBound H d) :
    ((graphPlan G H hG hH).requests solver).length ≤ 12 * n ^ 2 :=
  (graphPlan_counts solver G H hG hH).2

end GI.Graph
