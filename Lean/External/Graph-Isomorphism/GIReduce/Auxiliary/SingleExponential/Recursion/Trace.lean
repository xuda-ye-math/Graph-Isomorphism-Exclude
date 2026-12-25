module

public import GIReduce.Query
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Fused traversal of an adaptive dialogue

One evaluation returns a reply, the requests in their original order,
the local Query charges and the aggregate of all child visits. Local
Query charges record explicit fees. They do not by themselves certify
the cost of executing the local transformations on the RAM.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

structure Receipt where
  visits : ℕ
  charged : ℕ
  peak : ℕ
  bound : charged ≤ visits * peak

namespace Receipt

def empty : Receipt := ⟨0,0,0,le_rfl⟩

def one (fee : ℕ) : Receipt := ⟨1,fee,fee,(one_mul _).ge⟩

def join (a b : Receipt) : Receipt where
  visits := a.visits + b.visits
  charged := a.charged + b.charged
  peak := max a.peak b.peak
  bound := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (a.bound.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (b.bound.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

variable {Q A : Type*}

def total (f : Q → Receipt) (xs : List Q) : Receipt :=
  xs.foldr (fun q b => (f q).join b) empty

theorem total_visits (f : Q → Receipt) (xs : List Q) :
    (total f xs).visits = (xs.map fun q => (f q).visits).sum := by
  induction xs with
  | nil => rfl
  | cons q qs ih => exact congrArg ((f q).visits + ·) ih

theorem total_charged (f : Q → Receipt) (xs : List Q) :
    (total f xs).charged = (xs.map fun q => (f q).charged).sum := by
  induction xs with
  | nil => rfl
  | cons q qs ih => exact congrArg ((f q).charged + ·) ih

def collect (f : Q → A × Receipt) : List Q → List A × Receipt
  | [] => ([],empty)
  | q :: qs =>
    let v := f q
    let t := collect f qs
    (v.1 :: t.1, v.2.join t.2)

theorem collect_eq (f : Q → A × Receipt) (xs : List Q) :
    collect f xs = (xs.map fun q => (f q).1, total (fun q => (f q).2) xs) := by
  induction xs with
  | nil => rfl
  | cons q qs ih => rw [collect, ih]; rfl

end Receipt

structure Execution (Q A : Type*) where
  value : A
  requests : List Q
  localCost : ℕ
  children : Receipt

namespace Execution

variable {Q A : Type*} {Reply : Q → Type*} (f : ∀ q, Reply q × Receipt)

def run : Query Reply A → Execution Q A
  | .done x => ⟨x,[],0,.empty⟩
  | .charge n p =>
    let t := run p
    {t with localCost := n + t.localCost}
  | .ask q k =>
    let v := f q
    let t := run (k v.1)
    ⟨t.value,q :: t.requests,t.localCost,v.2.join t.children⟩

theorem run_eq (p : Query Reply A) :
    let reply := fun q => (f q).1
    run f p = ⟨p.run reply,p.requests reply,p.localCost reply,
      Receipt.total (fun q => (f q).2) (p.requests reply)⟩ := by
  induction p with
  | done x => rfl
  | charge n p ih => rw [run, ih]; rfl
  | ask q k ih => rw [run, ih]; rfl

def bill (t : Execution Q A) := (Receipt.one t.localCost).join t.children

theorem fee (p : Query Reply A) :
    (run f p).bill.charged = p.localCost (fun q => (f q).1) +
      ((p.requests (fun q => (f q).1)).map fun q => (f q).2.charged).sum := by
  rw [run_eq]
  exact congrArg (_ + ·) (Receipt.total_charged _ _)

end Execution

end GI.Auxiliary.SingleExponential.Recursion
