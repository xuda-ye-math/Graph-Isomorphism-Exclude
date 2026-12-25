module

public import GIReduce.Auxiliary.SingleExponential.Replay.Descent

@[expose] public section

/-!
# Ordered exact probes of a bounded family

Visit every occurrence in the given numbering. Replies are indexed
by occurrence as well, so projections to identical requests need no
deduplication or test of equality on the request type.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Recursion

universe u v

namespace Batch

variable {Q : Type u} {Reply : Q → Type v}

def poll : {n : ℕ} → (f : Fin n → Q) → Query Reply (∀ i, Reply (f i))
  | 0, _ => .done fun i => Fin.elim0 i
  | _+1, f => .ask (f 0) fun a =>
      (poll fun i => f i.succ).bind fun r => .done (Fin.cases a r)

variable (get : ∀ q, Reply q) {n : ℕ} (f : Fin n → Q)

theorem ordered : (poll f).requests get = (List.finRange n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [poll,Query.requests,Query.requests_bind,ih,Query.requests,List.append_nil,
      List.finRange_succ,List.map_cons,List.map_map]
    rfl

theorem exact : (poll f).run get = fun i => get (f i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [poll,Query.run,Query.run_bind,ih,Query.run]
    funext i
    cases i using Fin.cases <;> rfl

end Batch

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}

structure Batch (x : Node B read) (c : ℕ) where
  k : Kind x.size
  n : ℕ
  count : n ≤ k.limit c
  issue : Fin n → x.Child c k
  back : (∀ i, (issue i).val.Answer) → x.Restriction

namespace Batch

variable {x : Node B read} (b : Batch x c)

def query : x.Probes c b.k :=
  (poll (Reply := fun y : x.Child c b.k => y.val.Answer) b.issue).bind fun r => .done (b.back r)

theorem schedule (get : ∀ y : x.Child c b.k, y.val.Answer) :
    (b.query.requests get) = (List.finRange b.n).map b.issue := by
  rw [query,Query.requests_bind,ordered,Query.requests,List.append_nil]

theorem length (get : ∀ y : x.Child c b.k, y.val.Answer) :
    (b.query.requests get).length ≤ b.k.limit c := by
  rw [b.schedule,List.length_map,List.length_finRange]
  exact b.count

def instruction (normal : Node B read → Type v) : x.Instruction normal c :=
  .family b.k b.query b.length

variable (D : Contract.{u,v} B read c)

abbrev job (i : Fin b.n) : D.Job := .compare (b.issue i).val

theorem requests :
    D.requests x (b.instruction D.Normal) = (List.finRange b.n).map (b.job D) := by
  rw [instruction,Contract.requests,b.schedule,List.map_map]
  rfl

theorem reply : D.reply x (b.instruction D.Normal) = b.back (fun i => D.probeAnswer x (b.issue i)) := by
  rw [instruction,Contract.reply,query,Query.run_bind,exact,Query.run]

theorem preserves (e : P → ℕ) (h : ∀ i, e (b.issue i).val.p ≤ e x.p) {j : D.Job}
    (hj : j ∈ D.requests x (b.instruction D.Normal)) :
    e (Contract.Job.node D j).p ≤ e x.p := by
  rw [b.requests] at hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact h i

end Batch
end GI.Auxiliary.SingleExponential.Recursion
