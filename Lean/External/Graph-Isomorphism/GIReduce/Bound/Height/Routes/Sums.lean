module

public import GIReduce.Bound.Height.Routes.Dialogue

@[expose] public section

/-!
# Accounting for all visited callbacks

Lists retain repeated requests, so every recursive visit contributes
once to the relevant generation budget, even when two calls ask
identical questions.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

namespace Route

variable {α β : Type*} (l : List α) (v : α → List β)

theorem count_flat {n : ℕ} (h : ∀ x, (v x).length ≤ n) :
    (l.flatMap v).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm _ n]
    exact Nat.add_le_add (h x) ih

theorem charge_flat (m : α → ℕ) (p : β → ℕ)
    (h : ∀ x, ((v x).map p).sum ≤ m x) :
    ((l.flatMap v).map p).sum ≤ (l.map m).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem price_flat (m : α → ℕ) (p : β → ℕ) {n : ℕ}
    (h : ∀ x, m x ≤ n + ((v x).map p).sum) :
    (l.map m).sum ≤ l.length*n + ((l.flatMap v).map p).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul]
    apply (Nat.add_le_add (h x) ih).trans
    omega

theorem length_sum (l : List α) (v : α → List β) :
    (l.flatMap v).length = (l.map (fun x => (v x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]

end Route

open GI.Faithful.Inflated

variable {d a k b : ℕ} {j : Internal d} {c : Rules} {r : Tables.Rates}
    (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d) (A : AffineSolver d k)
    (ha : A.Priced b) (fee : ℕ) (R : Router j a r c)
    (recursiveCalls : F.Recalls ht hd k c) (f : F.ShortAnswers c)

theorem routed_length :
    (F.visited ht hd A ha fee R recursiveCalls f).length ≤ (7+6*F.taskMass)*2 := by
  refine (Route.count_flat _ _ (n := 2) (fun q => (F.routing ht hd R recursiveCalls q).count f)).trans ?_
  exact Nat.mul_le_mul_right _ (F.layers_length ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))

theorem routed_allowance :
    ((F.visited ht hd A ha fee R recursiveCalls f).map Pending.allowance).sum ≤ 2^18*F.taskMass := by
  refine le_trans ?_ (F.layers_allowance ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))
  exact Route.charge_flat _ _ _ _ (fun q => (F.routing ht hd R recursiveCalls q).charge f)

theorem routed_equations :
    ((F.visited ht hd A ha fee R recursiveCalls f).map Pending.equations).sum ≤ 12*F.taskMass := by
  refine le_trans ?_ (F.layers_equations ht hd A ha fee (F.routedAnswers ht hd R recursiveCalls f))
  exact Route.charge_flat _ _ _ _ (fun q => (F.routing ht hd R recursiveCalls q).equations f)

end GI.Faithful.Ordinary.Frame
