module

public import Isomorphism.First.Alternative.Candidate.Source.Batch
public import Isomorphism.First.Alternative.Candidate.Source.Code

@[expose] public section

/-!
# Interrupted executions of the compiled code

Between two adjacent log entries the same resumption program always
runs. The actual saved word, including any compiler-generated path,
is quantified by the interrupted execution and has to be produced by
the program. The price is the sum over all intervals.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

variable {X E : Type*}

inductive Path (C : Channel X E) (resume : Program) :
    Program → Stores E → Stores E → List X → ℕ → Prop where
  | done {p s t n} (run : Batch p s t n) : Path C resume p s t [] n
  | ask {p s t x w l n m} (emit : Batch p s (C.pause x w) n)
      (next : Path C resume resume (C.after x w) t l m) :
      Path C resume p s t (x::l) (n+m)

variable {C : Channel X E} {R p q : Program} {s t u : Stores E} {l : List X} {n m : ℕ}

theorem Path.mono (h : Path C R p s t l n) (le : n ≤ m) : Path C R p s t l m := by
  cases h with
  | done run => exact .done (run.mono le)
  | @ask _ _ _ _ _ _ i j emit next =>
    rw [show m = (m-j)+j by omega]
    exact .ask (emit.mono (by omega)) next

theorem Path.front (h : Path C R q t u l m) (pref : Leads p s q t n) :
    Path C R p s u l (n+m) := by
  cases h with
  | done run => exact .done (pref run)
  | ask emit next =>
    rw [← Nat.add_assoc]
    exact .ask (pref emit) next

def Routes (C : Channel X E) (f : Bool) (R p : Program) : Prop :=
  ∀ x w, Leads R (C.after x (f::w)) p (C.after x w) 3

theorem left_route (C : Channel X E) (p q : Program) :
    Routes C false (route C.saved p q) p := by
  intro x w
  exact (Leads.no (by intro a; simp [Test.eval,Channel.after])).trans
    ((C.pop_run x w false).leads p)

theorem right_route (C : Channel X E) (p q : Program) :
    Routes C true (route C.saved p q) q := by
  intro x w
  exact (Leads.yes (by intro a; simp [Test.eval,Channel.after])).trans
    ((C.pop_run x w true).leads q)

end GI.Graph.FirstPlans.Alternative.Candidate.Source
