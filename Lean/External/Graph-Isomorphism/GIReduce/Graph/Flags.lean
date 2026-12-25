module

public import GIReduce.Graph.ComponentTable
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The graph reduction to strings

The conditional procedure returns an actual isomorphism on success. The
quantitative statement here counts string requests on the resulting
adaptive trace. It makes no assertion about local bit operations.
-/

noncomputable section

namespace GI

namespace Graph

variable {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
  {d : ℕ} (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)

/-- One table entry for every ordered pair, within and between the graphs. -/
def tablePlan (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Plan d (ComponentTable G H) :=
  batch fun i => batch fun j =>
    connectedPlan hd (degreeBound_piece hG hH i) (degreeBound_piece hG hH j)
      (piece_connected i) (piece_connected j)

theorem tablePlan_exact (solver : StringSolver d) :
    TableExact ((tablePlan hd hG hH).run solver) := by
  intro i j
  rw [tablePlan, batch_run, batch_run, Option.isSome_iff_ne_none, ne_eq,
    connectedPlan_none, not_not]

theorem tablePlan_count (solver : StringSolver d) {n : ℕ}
    (hV : Nat.card V ≤ n) (hW : Nat.card W ≤ n) :
    ((tablePlan hd hG hH).requests solver).length ≤ 12 * n ^ 4 := by
  have hc := index_size hV hW G H
  rw [show 12 * n ^ 4 = (n+n) * ((n+n) * (n * (3*n))) from by ring]
  unfold tablePlan
  refine (batch_count _ solver ?_).trans (Nat.mul_le_mul_right _ hc)
  intro i
  refine (batch_count _ solver ?_).trans (Nat.mul_le_mul_right _ hc)
  intro j
  exact connectedPlan_count _ _ _ _ _ _ (carrier_size hV hW i) (carrier_size hV hW j)

/-- It suffices to bound requests of a single two-root stage plan. -/
theorem tablePlan_requests (solver : StringSolver d) {n : ℕ}
    (hV : Nat.card V ≤ n) (hW : Nat.card W ≤ n) (P : Request d → Prop)
    (h : ∀ {X : Type} [Finite X] {F : SimpleGraph X} {R : Set X},
      Nat.card X ≤ n+n → R.ncard ≤ 2 →
      ∀ (hF : DegreeBound F d) (hR : R.ncard ≤ d) (k : ℕ),
        ∀ q ∈ (stagePlan hF hR k).requests solver, P q) :
    ∀ q ∈ (tablePlan hd hG hH).requests solver, P q := by
  intro q hq
  rw [tablePlan, mem_batch_requests] at hq
  obtain ⟨i, hi⟩ := hq
  rw [mem_batch_requests] at hi
  obtain ⟨j, hj⟩ := hi
  obtain ⟨t, ht⟩ := connectedPlan_requests _ _ _ _ _ _ hj
  exact h (by rw [Nat.card_sum]; exact Nat.add_le_add (carrier_size hV hW i) (carrier_size hV hW j))
    (roots_ncard _ _).le _ _ _ q ht

/-- The output of the component reduction before forgetting its proof. -/
def isoPlan (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Plan d (Option (G ≃g H)) :=
  (tablePlan hd hG hH).bind fun t => .done (fromTable t)

theorem isoPlan_none (solver : StringSolver d) :
    (isoPlan hd hG hH).run solver = none ↔ ¬ Nonempty (G ≃g H) := by
  rw [isoPlan, Query.run_bind, Query.run]
  exact fromTable_none_iff _ (tablePlan_exact _ _ _ _)

section Public

variable {n : ℕ}

/-- The degree parameter is raised to five once, before all comparisons. -/
def graphPlan (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Plan (max 5 d) (Option (Equiv.Perm (Fin n))) :=
  if n = 0 then .done (some (Equiv.refl _))
  else
    (isoPlan (d := max 5 d) (by omega) (hG.mono (le_max_right _ _))
      (hH.mono (le_max_right _ _))).bind fun result =>
      .done (result.map (fun f => f.toEquiv))

def compareGraphs (solver : StringSolver (max 5 d)) (G H : SimpleGraph (Fin n))
    (hG : DegreeBound G d) (hH : DegreeBound H d) : Option (Equiv.Perm (Fin n)) :=
  (graphPlan G H hG hH).run solver

/-- There are at most `(2n)²` component comparisons, `n` choices of second
root, `n` layers and three filters per layer. -/
theorem graphPlan_count (solver : StringSolver (max 5 d)) (G H : SimpleGraph (Fin n))
    (hG : DegreeBound G d) (hH : DegreeBound H d) :
    ((graphPlan G H hG hH).requests solver).length ≤ 12 * n ^ 4 := by
  unfold graphPlan
  split
  · exact Nat.zero_le _
  · rw [Query.requests_bind, Query.requests, List.append_nil,
      isoPlan, Query.requests_bind, Query.requests, List.append_nil]
    exact tablePlan_count _ _ _ _ (by simp) (by simp)

end Public
end Graph

/-- PP 11, the mathematical witness and decision part of the flag reduction.
The only solver parameter provides complete string stabilizers. -/
theorem flags_of_string {n d : ℕ} (solver : Graph.StringSolver (max 5 d))
    (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Correct G H (Graph.compareGraphs solver G H hG hH) := by
  unfold Graph.compareGraphs Graph.graphPlan
  split
  · subst n
    exact correct_empty G H
  · rw [Query.run_bind, Query.run]
    cases h : Query.run solver (Graph.isoPlan (d := max 5 d) (by omega)
      (hG.mono (le_max_right _ _)) (hH.mono (le_max_right _ _))) with
    | none => exact (Graph.isoPlan_none _ _ _ solver).mp h
    | some f => exact correct_of_iso f

end GI
