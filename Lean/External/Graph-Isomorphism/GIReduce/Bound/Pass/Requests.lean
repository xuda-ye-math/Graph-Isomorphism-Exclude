module

public import GIReduce.Query.Bounds
public import GITheory.Bound.Cost.Polynomial

@[expose] public section

/-!
# I2. Substitution of adaptive requests at two different scales

One reduction may generate requests of different lengths. The uniform
substitution theorem charges each at the maximum length allowed by the caller
without imposing any equality between its mixed work and its number of calls.
-/

namespace GI

universe u v w u' v'

namespace Bound.Prices

def limits (p : Prices) (sc : Scales) (N : ℕ) : Query.Limits :=
  ⟨p.work.eval sc.F N, p.calls.eval sc.P N, p.bits.eval sc.P N⟩

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
    {R : Type u'} {Response : R → Type v'}
    {sc : Scales} {N : ℕ} {p q : Prices} {f : ∀ x, Reply x}
    {bits : Q → ℕ} {rbits : R → ℕ} {program : Query Reply α}
    {resolve : ∀ x, Query Response (Reply x)} {service : ∀ r, Response r}

theorem within_mono {M : ℕ} (h : Query.Within bits f program (p.limits sc M)) (hm : M ≤ N) :
    Query.Within bits f program (p.limits sc N) :=
  ⟨le_trans h.1 (p.work.mono_size _ hm), le_trans h.2.1 (p.calls.mono_size _ hm),
    fun x hx => le_trans (h.2.2 x hx) (p.bits.mono_size _ hm)⟩

theorem within_substitute (hd : 2 ≤ sc.d) (hn : 2 ≤ N)
    (ho : Query.Within bits (Query.induced resolve service) program (p.limits sc N))
    (hi : ∀ x, bits x ≤ p.bits.eval sc.P N →
      Query.Within rbits service (resolve x) (q.limits sc (bits x))) :
    Query.Within rbits service (program.substitute resolve) ((p.thenRun q).limits sc N) := by
  have he := Query.Within.substitute ho
    (inner := q.limits sc (p.bits.eval sc.P N))
    (fun x hx => within_mono (hi x hx) hx)
  exact ⟨le_trans he.1 (p.work_substitute q hd hn),
    le_trans he.2.1 (p.calls_substitute q sc N).le,
    fun y hy => le_trans (he.2.2 y hy) (p.bits_substitute q sc N).le⟩

/-- Closing a reduction with a solver whose running time uses the mixed scale. -/
theorem total_work (hd : 2 ≤ sc.d) (hn : 2 ≤ N)
    (h : Query.Within bits f program (p.limits sc N))
    (cost : Q → ℕ) (unit : Monomial)
    (bound : ∀ x, bits x ≤ p.bits.eval sc.P N → cost x ≤ unit.eval sc.F (bits x)) :
    program.totalCost f cost ≤
      (p.work.plus (p.calls.asWork.product (unit.substitute p.bits.asWork))).eval sc.F N := by
  let inner : Prices := ⟨unit, ⟨0, 0⟩, ⟨0, 0⟩⟩
  apply le_trans _ (p.work_substitute inner hd hn)
  exact Query.Within.totalCost h cost _ fun x hx =>
    le_trans (bound x hx) (unit.mono_size _ hx)

end Bound.Prices

namespace Query

variable {Q : Type u} {R : Type u'} {Reply : R → Type v} {α : Type w}
    (rename : Q → R) (service : ∀ r, Reply r)

/-- Relabel queries while leaving the reply type and all work unchanged. -/
def reindex (p : Query (fun x => Reply (rename x)) α) : Query Reply α :=
  p.substitute fun x => Query.request (rename x)

theorem reindex_run (p : Query (fun x => Reply (rename x)) α) :
    (p.reindex rename).run service = p.run (fun x => service (rename x)) := by
  rw [reindex, run_substitute]
  rfl

theorem reindex_cost (p : Query (fun x => Reply (rename x)) α) :
    (p.reindex rename).localCost service = p.localCost (fun x => service (rename x)) := by
  unfold reindex
  induction p <;> simp_all [substitute, localCost, request, bind]

theorem reindex_requests (p : Query (fun x => Reply (rename x)) α) :
    (p.reindex rename).requests service =
      (p.requests (fun x => service (rename x))).map rename := by
  unfold reindex
  induction p <;> simp_all [substitute, requests, request, bind]

theorem reindex_within {p : Query (fun x => Reply (rename x)) α}
    {bits : R → ℕ} {b : Limits}
    (h : Within (fun x => bits (rename x)) (fun x => service (rename x)) p b) :
    Within bits service (p.reindex rename) b := by
  unfold Within
  rw [reindex_cost, reindex_requests, List.length_map]
  refine ⟨h.1, h.2.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact h.2.2 x hx

end Query

end GI
