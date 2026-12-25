module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Branch
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

/-!
# Charging all visited nodes

The local work and the number of external calls have separate
rates. Neither estimate uses validity of the external service.
The upper bound counts all repeated occurrences of each child.
-/

namespace GI.Tasks.Branch.Program

universe u v w i k

variable {B : Branch.{u,v,w}} {E : Type i} {Response : E → Type k}
    (P : B.Program Response) (x : B.Node) (f : ∀ q, Response q)


abbrev Meter (Response : E → Type k) (B : Branch.{u,v,w}) :=
  ∀ (x : B.Node), Query Response (B.Reply x) → (∀ q, Response q) → ℕ

def Charged (meter : Meter Response B) (rate : ℕ) : Prop :=
  ∀ x (r : B.Calls Response x) (f : ∀ q, Response q),
    meter x (P.expand x r) f ≤ rate +
      ((P.visits x r f).map (fun q => meter (B.next x q) (r q) f)).sum

private theorem sum_mono {I : Type v} (l : List I) (g h : I → ℕ) {rate : ℕ}
    (hle : ∀ i, g i ≤ h i * rate) :
    (l.map g).sum ≤ (l.map h).sum * rate := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (hle i) ih

theorem charged {meter : Meter Response B} {rate : ℕ} (h : P.Charged meter rate) :
    meter x (P.execute x) f ≤ P.count f x * rate := by
  induction x using B.wellFounded.induction with
  | h x ih =>
    rw [P.unfold_execute,P.unfold_count,add_mul,one_mul]
    exact (h x _ f).trans (Nat.add_le_add_left
      (sum_mono (P.trace x f) _ _ fun q => ih _ (B.step x q)) _)

structure Priced (work calls : ℕ) : Prop where
  work : P.Charged (fun _ t g => t.localCost g) work
  calls : P.Charged (fun _ t g => (t.requests g).length) calls

variable {work calls : ℕ} (h : P.Priced work calls)
include h

theorem localCost : (P.execute x).localCost f ≤ P.count f x * work :=
  P.charged x f h.work

theorem requests : ((P.execute x).requests f).length ≤ P.count f x * calls :=
  P.charged x f h.calls

end GI.Tasks.Branch.Program
