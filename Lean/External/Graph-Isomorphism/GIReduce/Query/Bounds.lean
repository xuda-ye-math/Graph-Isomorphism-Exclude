module

public import GIReduce.Query.Substitute
public import GIReduce.Query.Trace

@[expose] public section

/-!
# Propagation of time, multiplicity and bit bounds

Only the request count multiplies the per-request budget. The expense of
the caller does not multiply the expense of a callee.
-/

namespace GI.Query

universe u v w u' v'

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
    {R : Type u'} {Response : R → Type v'}

structure Limits where
  work : Nat
  calls : Nat
  bits : Nat

def Limits.thenRun (outer inner : Limits) : Limits :=
  ⟨outer.work + outer.calls * inner.work, outer.calls * inner.calls, inner.bits⟩

theorem Limits.thenRun_assoc (a b c : Limits) :
    (a.thenRun b).thenRun c = a.thenRun (b.thenRun c) := by
  simp [thenRun, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

def Within (bits : Q → Nat) (service : ∀ q, Reply q) (p : Query Reply α) (b : Limits) : Prop :=
  p.localCost service ≤ b.work ∧ (p.requests service).length ≤ b.calls ∧
    ∀ q ∈ p.requests service, bits q ≤ b.bits

theorem map_sum_le (l : List Q) (cost : Q → Nat) (b : Nat) (h : ∀ q ∈ l, cost q ≤ b) :
    (l.map cost).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * b)]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..)) (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

theorem flatMap_length_le (l : List Q) (f : Q → List R) (b : Nat)
    (h : ∀ q ∈ l, (f q).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul, Nat.add_comm (_ * b)]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..)) (ih fun t ht => h _ (List.mem_cons_of_mem _ ht))

variable {outer inner : Limits} {p : Query Reply α} {qbits : Q → Nat} {rbits : R → Nat}
    {service : ∀ r, Response r} {resolve : ∀ q, Query Response (Reply q)}

/-- Uniform estimates on a length ball suffice for adaptive substitution. -/
theorem Within.substitute
    (ho : Within qbits (induced resolve service) p outer)
    (hi : ∀ q, qbits q ≤ outer.bits → Within rbits service (resolve q) inner) :
    Within rbits service (p.substitute resolve) (outer.thenRun inner) := by
  have inner_ok := fun q h => hi q (ho.2.2 q h)
  unfold Within
  rw [localCost_substitute, requests_substitute]
  refine ⟨Nat.add_le_add ho.1 ?_, ?_, ?_⟩
  · exact Nat.le_trans (map_sum_le _ _ inner.work fun q h => (inner_ok q h).1)
      (Nat.mul_le_mul_right _ ho.2.1)
  · exact Nat.le_trans (flatMap_length_le _ _ inner.calls fun q h => (inner_ok q h).2.1)
      (Nat.mul_le_mul_right _ ho.2.1)
  · intro r hr
    obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
    exact (inner_ok q hq).2.2 r hr

theorem Within.totalCost {answer : ∀ q, Reply q} (h : Within qbits answer p outer)
    (cost : Q → Nat) (K : Nat) (bound : ∀ q, qbits q ≤ outer.bits → cost q ≤ K) :
    p.totalCost answer cost ≤ outer.work + outer.calls * K :=
  Nat.add_le_add h.1
    (Nat.le_trans (map_sum_le _ _ _ fun q hq => bound q (h.2.2 q hq))
      (Nat.mul_le_mul_right _ h.2.1))

theorem Within.validTrace {spec : Contract Reply} {answer : ∀ q, Reply q}
    (h : Within spec.inputBits answer p outer)
    (legal : ∀ q ∈ p.requests answer, spec.legal q)
    (valid : ∀ q, spec.legal q → spec.inputBits q ≤ outer.bits →
      spec.exactReply q (answer q) ∧ spec.outputBits q (answer q) ≤ spec.outputLimit q) :
    ∃ log c, ValidTrace spec p (p.run answer) log c ∧
      c ≤ outer.work ∧ log.length ≤ outer.calls ∧
      ∀ e ∈ log, spec.inputBits e.1 ≤ outer.bits ∧
        spec.outputBits e.1 e.2 ≤ spec.outputLimit e.1 := by
  refine ⟨_, _, trace_of_run answer p (fun q hq =>
    ⟨legal q hq, valid q (legal q hq) (h.2.2 q hq)⟩), h.1, ?_, ?_⟩
  · rw [List.length_map]
    exact h.2.1
  · intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨h.2.2 q hq, (valid q (legal q hq) (h.2.2 q hq)).2⟩

end GI.Query
