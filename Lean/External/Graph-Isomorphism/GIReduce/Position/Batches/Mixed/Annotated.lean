module

public import GIReduce.Position.Batches.Mixed.Only

@[expose] public section

/-!
# Attaching computed data to each occurrence in a dialogue

The data can depend on the original job that produced a question.
Unlike a proposition on the question type alone, annotations are
available at run time for constructing recursive inputs.
-/

namespace GI.Position.Batches.Mixed

universe u v w z

variable {Q R α β : Type*} {A : Q → Type v} {B : R → Type z}
  (P : Q → Type w) (T : R → Type u)

def Annotated : Query A α → Type (max v w)
  | .done _ => PUnit
  | .charge _ p => Annotated p
  | .ask q k => P q × ∀ a, Annotated (k a)

variable {P T} {p : Query A α}

namespace Annotated

def all (h : ∀ q, P q) : (p : Query A α) → Annotated P p
  | .done _ => PUnit.unit
  | .charge _ p => all h p
  | .ask q k => ⟨h q,fun a => all h (k a)⟩

def bind {k : α → Query A β} (hk : ∀ x, Annotated P (k x)) :
    (p : Query A α) → Annotated P p → Annotated P (p.bind k)
  | .done x,_ => hk x
  | .charge _ p,h => bind hk p h
  | .ask _ l,h => ⟨h.1,fun a => bind hk (l a) (h.2 a)⟩

def substitute {resolve : ∀ q, Query B (A q)} (h : ∀ q, P q → Annotated T (resolve q)) :
    (p : Query A α) → Annotated P p → Annotated T (p.substitute resolve)
  | .done _,_ => PUnit.unit
  | .charge _ p,hp => substitute h p hp
  | .ask q k,hp => bind (fun a => substitute h (k a) (hp.2 a)) _ (h q hp.1)

def any_substitute (p : Query A α) {resolve : ∀ q, Query B (A q)}
    (h : ∀ q, Annotated T (resolve q)) : Annotated T (p.substitute resolve) :=
  substitute (P := fun _ => Unit) (fun q _ => h q) p (all (fun _ => ()) _)

def gather {I : Type*} {save : ∀ q, A q → α} {issue : I → Q}
    (h : ∀ i, P (issue i)) : (ids : List I) → Annotated P (Query.gather save issue ids)
  | [] => PUnit.unit
  | i :: is => ⟨h i,fun a => bind (P := P)
      (k := fun r : Query.Saved save issue is => .done (r.cons i a))
      (fun _ => PUnit.unit) _ (gather h is)⟩

def program : (p : Query A α) → Annotated P p → Query (fun q : Σ q, P q => A q.1) α
  | .done x,_ => .done x
  | .charge c p,h => .charge c (program p h)
  | .ask q k,h => .ask ⟨q,h.1⟩ (fun a => program (k a) (h.2 a))

variable (f : ∀ q : Σ q, P q, A q.1) (g : ∀ q, A q)
  (e : ∀ q : Σ q, P q, f q = g q.1) (hp : Annotated P p)

include e in
theorem run : (program p hp).run f = p.run g := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih hp
  | ask q k ih =>
    rw [program,Query.run,e]
    exact ih _ _

include e in
theorem requests : ((program p hp).requests f).map Sigma.fst = p.requests g := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih hp
  | ask q k ih =>
    rw [program,Query.requests,e,List.map_cons]
    exact congrArg (List.cons q) (ih _ _)

end Annotated

end GI.Position.Batches.Mixed
