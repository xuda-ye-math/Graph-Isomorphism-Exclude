module

public import GIReduce.Query

@[expose] public section

/-!
# Legal adaptive traces

A trace records the request and the actual compressed reply at each visit.
Repeated requests may receive different valid representatives. Soundness
against all valid traces therefore also applies to deterministic services.
-/

namespace GI.Query

universe u v w z

variable {Q : Type u} {Reply : Q → Type v} {α : Type w} {β : Type z}

structure Contract {Q : Type u} (Reply : Q → Type v) where
  legal : Q → Prop
  exactReply : ∀ q, Reply q → Prop
  inputBits : Q → Nat
  outputBits : ∀ q, Reply q → Nat
  outputLimit : Q → Nat

def Contract.accepts (spec : Contract Reply) (q : Q) (a : Reply q) : Prop :=
  spec.legal q ∧ spec.exactReply q a ∧ spec.outputBits q a ≤ spec.outputLimit q

abbrev Log {Q : Type u} (Reply : Q → Type v) := List (Σ q, Reply q)

/-- The last index is the exact local fee, exclusive of all service calls. -/
inductive ValidTrace (spec : Contract Reply) :
    Query Reply α → α → Log Reply → Nat → Prop
  | done (x : α) : ValidTrace spec (.done x) x [] 0
  | charge {p : Query Reply α} {x log c} (n : Nat) (h : ValidTrace spec p x log c) :
      ValidTrace spec (.charge n p) x log (n + c)
  | ask {q : Q} {k : Reply q → Query Reply α} {a : Reply q} {x log c}
      (ok : spec.accepts q a) (h : ValidTrace spec (k a) x log c) :
      ValidTrace spec (.ask q k) x (⟨q, a⟩ :: log) c

variable {spec : Contract Reply} {p : Query Reply α} {x : α} {y : β}
    {log log' : Log Reply} {c c' : Nat}

theorem ValidTrace.members (h : ValidTrace spec p x log c) :
    ∀ entry ∈ log, spec.accepts entry.1 entry.2 := by
  induction h with
  | done => simp
  | charge _ _ ih => exact ih
  | ask ok _ ih =>
    intro entry he
    rcases List.mem_cons.mp he with rfl | he
    · exact ok
    · exact ih entry he

theorem ValidTrace.bind {f : α → Query Reply β}
    (h : ValidTrace spec p x log c) (g : ValidTrace spec (f x) y log' c') :
    ValidTrace spec (p.bind f) y (log ++ log') (c + c') := by
  induction h with
  | done => simpa [Query.bind]
  | charge n _ ih =>
    rw [Query.bind, Nat.add_assoc]
    exact .charge n (ih g)
  | ask ok _ ih =>
    rw [Query.bind, List.cons_append]
    exact .ask ok (ih g)

theorem validTrace_bind_iff (f : α → Query Reply β) :
    ValidTrace spec (p.bind f) y log c ↔
      ∃ x l l' t t', ValidTrace spec p x l t ∧ ValidTrace spec (f x) y l' t' ∧
        log = l ++ l' ∧ c = t + t' := by
  constructor
  · intro h
    induction p generalizing log c with
    | done x => exact ⟨x, [], log, 0, c, .done _, h, rfl, (Nat.zero_add c).symm⟩
    | charge n p ih =>
      rw [Query.bind] at h
      cases h with
      | charge _ h =>
        obtain ⟨x, l, l', t, t', a, b, rfl, rfl⟩ := ih h
        exact ⟨x, _, _, _, _, .charge n a, b, rfl, (Nat.add_assoc ..).symm⟩
    | ask q k ih =>
      rw [Query.bind] at h
      cases h with
      | ask ok h =>
        obtain ⟨x, l, l', t, t', a, b, rfl, rfl⟩ := ih _ h
        exact ⟨x, _, _, _, _, .ask ok a, b, rfl, rfl⟩
  · rintro ⟨x, l, l', t, t', a, b, rfl, rfl⟩
    exact a.bind b

/-- Only service answers on the actual execution path need to be justified. -/
theorem trace_of_run (service : ∀ q, Reply q) (p : Query Reply α)
    (ok : ∀ q ∈ p.requests service, spec.accepts q (service q)) :
    ValidTrace spec p (p.run service)
      ((p.requests service).map fun q => ⟨q, service q⟩) (p.localCost service) := by
  induction p with
  | done _ => exact .done _
  | charge n _ ih => exact .charge n (ih ok)
  | ask q k ih =>
    exact .ask (ok q (List.mem_cons_self ..))
      (ih (service q) (fun r hr => ok r (List.mem_cons_of_mem q hr)))

end GI.Query
