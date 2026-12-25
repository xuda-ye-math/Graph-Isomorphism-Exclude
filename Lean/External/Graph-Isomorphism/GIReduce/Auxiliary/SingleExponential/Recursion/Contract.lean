module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Split
public import GIReduce.Auxiliary.SingleExponential.Recursion.Trace

@[expose] public section

/-!
# Adaptive probes for a normalized restriction

A restriction either ends locally, delegates once to a smaller restriction,
or uses one family of exact probes. The family is fixed before the first
reply. The count uses the actual request list, with all repetitions.
The smaller restriction has no continuation of its own.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C : ℕ} {B : History C} {P : Type u} {read : P → Instance} {c : ℕ}

structure Node (B : History C) (read : P → Instance) where
  p : P
  frame : Frame B (read p)

namespace Node

variable (x : Node B read)

abbrev Answer := x.frame.Answer
abbrev Restriction := x.frame.Restriction
noncomputable abbrev size := x.frame.size
noncomputable abbrev weight (c : ℕ) := x.size.weight c

def change (y : Frame B (read x.p)) : Node B read := ⟨x.p,y⟩

structure Report (c : ℕ) where
  value : x.Answer
  receipt : Receipt
  bound : receipt.visits ≤ x.weight c

abbrev Report.visits {x : Node B read} (r : x.Report c) := r.receipt.visits

structure Finding (c : ℕ) where
  value : x.Restriction
  chain : ℕ
  localCost : ℕ
  probes : Receipt
  chain_bound : chain ≤ x.size.M
  probe_bound : 4 * probes.visits ≤ x.weight c

end Node

inductive Kind (x : Size C) where
  | same (b : ℕ) (hb : 2 ≤ b)
  | fresh (positive : 0 < x.s)

namespace Kind

variable {x : Size C}

def limit (c : ℕ) : Kind x → ℕ
  | .same b _ => b ^ c
  | .fresh _ => 2 ^ (c * x.s)

def allows (c : ℕ) : Kind x → Size C → Prop
  | .same b _, y => x.Inherited y ∧ b * y.M ^ 16 ≤ x.M ^ 16
  | .fresh _, y => 4 * y.s ≤ 3 * x.s ∧ y.M ≤ 2 ^ (c * x.s) * x.M

variable (k : Kind x)

theorem pays {y : Size C} (hy : k.allows c y) {n : ℕ} (hn : n ≤ k.limit c) :
    4 * n * y.weight c ≤ x.weight c := by
  cases k with
  | same b hb => exact x.same c y hy.1 hb hn hy.2
  | fresh hp => exact x.fresh c y hy.1 hp hn hy.2

theorem smaller {y : Size C} (hy : k.allows c y) : y.weight c < x.weight c := by
  have hp : 1 ≤ k.limit c := by
    cases k with
    | same b hb => exact Nat.pow_pos (by omega : 0 < b)
    | fresh _ => exact Nat.two_pow_pos _
  have := k.pays hy hp
  have := y.positive_weight c
  omega

end Kind

namespace Node

variable (x : Node B read)

abbrev Child (c : ℕ) (k : Kind x.size) := {y : Node B read // k.allows c y.size}

abbrev Probes (c : ℕ) (k : Kind x.size) :=
  Query (fun y : x.Child c k => y.val.Answer) x.Restriction

inductive Instruction (Normal : Node B read → Type v) (c : ℕ) where
  | terminal (r : x.Restriction)
  | smaller (y : Node B read) (hn : Normal y) (h : x.size.Inherited y.size)
      (hd : y.size.M < x.size.M) (convert : y.Restriction → x.Restriction)
  | family (k : Kind x.size) (calls : x.Probes c k)
      (count : ∀ f, (calls.requests f).length ≤ k.limit c)

abbrev Service (c : ℕ) := ∀ y : Node B read, y.weight c < x.weight c → y.Report c

def probe (get : x.Service c) (k : Kind x.size) (calls : x.Probes c k)
    (count : ∀ f, (calls.requests f).length ≤ k.limit c) : x.Finding c := by
  let run := fun y : x.Child c k =>
    let result := get y.val (k.smaller y.property)
    (result.value,result.receipt)
  let t := Execution.run run calls
  refine ⟨t.value,1,t.localCost,t.children,x.size.positive,?_⟩
  unfold t
  rw [Execution.run_eq]
  change 4 * (Receipt.total (fun y => (run y).2)
    (calls.requests (fun y => (run y).1))).visits ≤ _
  rw [Receipt.total_visits]
  apply x.size.bounded_family c
  intro n hn
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hn
  rw [List.length_map]
  exact (Nat.mul_le_mul_left _ (get y.val (k.smaller y.property)).bound).trans
    (k.pays y.property (count _))

def delegate (y : Node B read) (h : x.size.Inherited y.size)
    (hd : y.size.M < x.size.M) (convert : y.Restriction → x.Restriction) (r : y.Finding c) :
    x.Finding c where
  value := convert r.value
  chain := r.chain + 1
  localCost := r.localCost
  probes := r.probes
  chain_bound := Nat.lt_of_le_of_lt r.chain_bound hd
  probe_bound := r.probe_bound.trans (x.size.contract c _ h hd).le

end Node

structure Contract (B : History C) (read : P → Instance) (c : ℕ) where
  Normal : Node B read → Type v
  inspect : ∀ x : Node B read, Split x.frame ⊕ Normal x
  restrict : ∀ x, Normal x → x.Instruction Normal c

end GI.Auxiliary.SingleExponential.Recursion
