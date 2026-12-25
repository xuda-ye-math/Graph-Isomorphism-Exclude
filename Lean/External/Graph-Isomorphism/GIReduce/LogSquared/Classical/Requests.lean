module

public import GIReduce.Query

@[expose] public section

/-!
# Counting operations in finite vector searches

The bounds here count service requests only. A caller installing the
search must also pay for the representation of replies and local work.
-/

namespace GI.LogSquared.Classical.Natural
variable {O : Type*} {R : O → Type*} {α β : Type*}

structure Counted (svc : ∀ q, R q) (z : Query R α) (y : α) (n : ℕ) : Prop where
  result : z.run svc = y
  count : (z.requests svc).length ≤ n

namespace Counted
variable {svc : ∀ q, R q} {z : Query R α} {y : α} {w : β} {a b : ℕ}

theorem ret (svc : ∀ q, R q) (y : α) (n : ℕ) :
    Counted svc (.done y) y n := ⟨rfl,Nat.zero_le _⟩

theorem bind (h : Counted svc z y a) {f : α → Query R β} (hf : Counted svc (f y) w b) :
    Counted svc (z.bind f) w (a+b) := by
  constructor
  · rw [Query.run_bind,h.result,hf.result]
  · rw [Query.requests_bind,h.result,List.length_append]
    exact Nat.add_le_add h.count hf.count

theorem map (h : Counted svc z y a) (f : α → β) :
    Counted svc (z.bind fun t => .done (f t)) (f y) a :=
  h.bind (f := fun t => .done (f t)) (ret _ _ 0)

theorem relax (h : Counted svc z y a) (hb : a ≤ b) : Counted svc z y b :=
  ⟨h.result,Nat.le_trans h.count hb⟩

theorem replace (h : Counted svc z y a) {r : α} (hr : y = r) : Counted svc z r a :=
  ⟨h.result.trans hr,h.count⟩

def collect (f : α → Query R β) : List α → Query R (List β)
  | [] => .done []
  | a::l => (f a).bind fun y => (collect f l).bind fun r => .done (y::r)

theorem collect_spec {f : α → Query R β} {g : α → β}
    (h : ∀ t, Counted svc (f t) (g t) a) (l : List α) :
    Counted svc (collect f l) (l.map g) (l.length*a) := by
  induction l with
  | nil => exact ret _ _ _
  | cons t l ih =>
    rw [collect,List.map_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (h t).bind ?_
    exact ih.map (g t :: ·)

end Counted
end GI.LogSquared.Classical.Natural

