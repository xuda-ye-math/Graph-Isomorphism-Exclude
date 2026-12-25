module

public import GIReduce.Query.Saved

@[expose] public section

/-!
# Restricting a dialogue to the questions it can issue

The predicate holds along every reply branch. The narrowed dialogue
therefore needs a service only on the certified subtype of questions.
A total extension may be used to transfer correctness and count proofs,
without evaluating the extension during the dialogue.
-/

namespace GI.Position.Batches.Mixed

variable {Q R α β : Type*} {A : Q → Type*} {B : R → Type*}
  (P : Q → Prop) (T : R → Prop)

def Only : Query A α → Prop
  | .done _ => True
  | .charge _ p => Only p
  | .ask q k => P q ∧ ∀ a, Only (k a)

variable {P T} {p : Query A α}

namespace Only

theorem all (p : Query A α) (h : ∀ q, P q) : Only P p := by
  induction p with
  | done => trivial
  | charge _ _ ih => exact ih
  | ask q _ ih => exact ⟨h q,ih⟩

theorem bind (hp : Only P p) {k : α → Query A β} (hk : ∀ x, Only P (k x)) :
    Only P (p.bind k) := by
  induction p with
  | done x => exact hk x
  | charge _ _ ih => exact ih hp
  | ask q l ih => exact ⟨hp.1,fun a => ih a (hp.2 a)⟩

theorem substitute (hp : Only P p) {resolve : ∀ q, Query B (A q)}
    (h : ∀ q, P q → Only T (resolve q)) : Only T (p.substitute resolve) := by
  induction p with
  | done => trivial
  | charge _ _ ih => exact ih hp
  | ask q k ih => exact (h q hp.1).bind (fun a => ih a (hp.2 a))

theorem any_substitute (p : Query A α) {resolve : ∀ q, Query B (A q)}
    (h : ∀ q, Only T (resolve q)) : Only T (p.substitute resolve) :=
  (all (P := fun _ => True) p (fun _ => trivial)).substitute (fun q _ => h q)

theorem gather {I : Type*} {save : ∀ q, A q → α} {issue : I → Q} (ids : List I)
    (h : ∀ i, P (issue i)) : Only P (Query.gather save issue ids) := by
  induction ids with
  | nil => trivial
  | cons i is ih => exact ⟨h i,fun _ => ih.bind (fun _ => trivial)⟩

def narrow : (p : Query A α) → Only P p → Query (fun q : Subtype P => A q.val) α
  | .done x,_ => .done x
  | .charge c p,h => .charge c (narrow p h)
  | .ask q k,h => .ask ⟨q,h.1⟩ (fun a => narrow (k a) (h.2 a))

variable (f : ∀ q : Subtype P, A q.val) (g : ∀ q, A q)
  (e : ∀ q : Subtype P, f q = g q.val) (hp : Only P p)

include e in
theorem narrow_run : (narrow p hp).run f = p.run g := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih hp
  | ask q k ih =>
    rw [narrow,Query.run,e]
    exact ih _ _

include e in
theorem narrow_requests : ((narrow p hp).requests f).map Subtype.val = p.requests g := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih hp
  | ask q k ih =>
    rw [narrow,Query.requests,e,List.map_cons]
    exact congrArg (List.cons q) (ih _ _)

include hp in
theorem valid (g : ∀ q, A q) (q : Q) (hq : q ∈ p.requests g) : P q := by
  induction p with
  | done => contradiction
  | charge _ _ ih => exact ih hp hq
  | ask r k ih =>
    rw [Query.requests] at hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact hp.1
    · exact ih _ (hp.2 _) h

end Only
end GI.Position.Batches.Mixed
