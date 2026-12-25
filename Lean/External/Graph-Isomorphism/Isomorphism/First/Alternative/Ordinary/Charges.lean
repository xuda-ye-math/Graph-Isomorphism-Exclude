module

public import Isomorphism.First.Alternative.Promoted.Plan

@[expose] public section

/-!
# Costs of individual internal presentations

All bounds concern the executed list with repetitions. Every issued
internal presentation is compact. Its degree and the local work of its
second pass are paid for by the very same inner dialogue, even when
the operation exponent is zero.
-/

namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful Candidate

theorem degree_charge {d : ℕ} (r : Short d) (e : ℕ) :
    r.internal.degree+2 ≤ r.conversionFee e := by
  have hm : 0 < r.measure := (by decide : 0 < 16).trans_le r.min_measure
  change r.sourceDegree+2 ≤ r.conversionUnits * r.measure^e
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  rw [Short.conversionUnits]
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem charge_at {Q R α : Type} {r : Q → Type} {u : R → Type}
    (p : Query r α) (resolve : ∀ z, Query u (r z)) (f : ∀ j, u j)
    (z : Q) (hz : z ∈ p.requests (Query.induced resolve f)) :
    (resolve z).localCost f ≤ (p.substitute resolve).localCost f := by
  rw [Query.localCost_substitute]
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun z => (resolve z).localCost f) hz)).trans (Nat.le_add_left _ _)

private theorem conversion {Q R α : Type} {r : Q → Type} {u : R → Type}
    (p : Query r α) (resolve : ∀ z, Query u (r z)) (f : ∀ j, u j)
    (small : R → Prop) (degree : R → ℕ)
    (h : ∀ z, ∀ j ∈ (resolve z).requests f,
      small j ∧ degree j+2 ≤ (resolve z).localCost f)
    (j : R) (hj : j ∈ (p.substitute resolve).requests f) :
    small j ∧ degree j+2 ≤ (p.substitute resolve).localCost f := by
  rw [Query.requests_substitute] at hj
  obtain ⟨z,hz,hj⟩ := List.mem_flatMap.mp hj
  exact ⟨(h z j hj).1,(h z j hj).2.trans (charge_at p resolve f z hz)⟩

namespace Family

variable (B : Family) {d : ℕ} (hd : 5 ≤ d) {x : Faithful.Input d}
    (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

abbrev Responses (x : Faithful.Input d) := ∀ j : B.strategy.params.First x, j.val.Reply

theorem first_size (f : B.Responses x) (j : B.strategy.params.First x)
    (hj : j ∈ (B.firstBody hd t hs).requests f) :
    j.val.Compact ∧ j.val.degree+2 ≤ (B.firstBody hd t hs).localCost f := by
  exact conversion ((B.solver d hd).expand _ t.frame (Ordinary.cut_exact t))
    (Ordinary.Solver.convert B.operation t hs) f (fun i => i.val.Compact)
    (fun i => i.val.degree) (by
      intro z i hi
      change i ∈ [Ordinary.asFirst t B.operation hs z] at hi
      obtain rfl := List.mem_singleton.mp hi
      have hc : z.val.internal.Compact := z.val.numbered.internal_compact _ _ _ _ _ _ _ _
      refine ⟨hc,?_⟩
      change z.val.internal.degree+2 ≤ z.val.conversionFee B.operation + 0
      exact degree_charge _ _) j hj

def responses (x : Faithful.Input d) (g : Replies B.strategy.params x) : B.Responses x :=
  Query.induced ((B.strategy.services d hd).passes.second x) g

theorem first_cost (g : Replies B.strategy.params x) :
    (B.firstBody hd t hs).localCost (B.responses hd x g) ≤ (B.inner hd t hs).localCost g := by
  rw [inner,Query.localCost_substitute]
  exact Nat.le_add_right _ _

theorem second_cost (g : Replies B.strategy.params x) (j : B.strategy.params.First x)
    (hj : j ∈ (B.firstBody hd t hs).requests (B.responses hd x g)) :
    (((B.strategy.services d hd).passes.second x) j).localCost g ≤
      (B.inner hd t hs).localCost g :=
  charge_at (B.firstBody hd t hs) ((B.strategy.services d hd).passes.second x) g j hj

end Family
end GI.Graph.FirstPlans.Alternative.Promoted
