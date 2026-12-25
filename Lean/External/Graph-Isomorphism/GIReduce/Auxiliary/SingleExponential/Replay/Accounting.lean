module

public import GIReduce.Auxiliary.SingleExponential.Replay.Plan

@[expose] public section

/-!
# Paying for every entry into a suspended child

An exact comparison reserves twice the visit weight. A restriction
reserves one copy. This pays for the edge as well as the whole child
computation, even when a smaller restriction only loses one unit.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Contract

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    (D : Contract.{u,v} B read c)

def fee : D.Job → ℕ
  | .compare x => 2 * x.weight c
  | .restrict x _ => x.weight c

def cost (js : List D.Job) := js.length + (js.map D.fee).sum

variable (x : Node B read)

private theorem familyCost {A : Type*} (xs : List A) (f : A → Node B read)
    (h : ∀ y ∈ xs, 4 * xs.length * (f y).weight c ≤ x.weight c) :
    D.cost (xs.map fun y => .compare (f y)) ≤ x.weight c := by
  have bound : 4 * (xs.map fun y => (f y).weight c).sum ≤ x.weight c := by
    apply x.size.bounded_family c
    intro n hn
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hn
    rw [List.length_map]
    exact h y hy
  apply le_trans _ bound
  clear h bound
  induction xs with
  | nil => simp [cost]
  | cons a l ih =>
    have pos : 0 < (f a).weight c := (f a).size.positive_weight c
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,fee] at ih ⊢
    omega

theorem comparisons_cost (s : Split x.frame ⊕ D.Normal x) :
    D.cost (D.comparisons x s) ≤ 2 * x.weight c := by
  cases s with
  | inl b =>
    exact (D.familyCost x b.expand x.change (fun _ hy => b.pay c hy)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  | inr h =>
    have hM := x.size.positive
    have hW : 4 * x.size.M ≤ x.weight c := x.size.chain c
    rw [comparisons]
    cases D.ruling x h with
    | empty | full => simp only [continuation,cost,List.length_cons,List.length_nil,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fee]; omega
    | proper l z hs _ _ =>
      have hk : 4 * (x.change (x.frame.cut l z hs.le)).weight c ≤ x.weight c :=
        x.frame.cut_cost c l z hs
      simp only [continuation,cost,List.length_cons,List.length_nil,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,fee]
      omega

theorem requests_cost (s : x.Instruction D.Normal c) :
    D.cost (D.requests x s) ≤ x.weight c := by
  cases s with
  | terminal => exact Nat.zero_le _
  | smaller y hn h hd convert =>
    have hlt : y.weight c < x.weight c := x.size.contract c _ h hd
    simp only [requests,cost,List.length_cons,List.length_nil,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,fee]
    omega
  | family k calls count =>
    exact D.familyCost x (calls.requests (D.probeAnswer x)) Subtype.val
      (fun y _ => k.pays y.property (count _))

theorem pays (j : D.Job) :
    (D.children j).length + ((D.children j).map D.fee).sum ≤ D.fee j := by
  cases j with
  | compare x => exact D.comparisons_cost x _
  | restrict x h => exact D.requests_cost x _

/-- Only the original permutation degree and charged dimension occur in
this counter. Both exponents depend only on the contract constants. -/
def fuel (c C s m : ℕ) := 8 * (2 ^ s) ^ (Size.rate c C + 512 + C) * m ^ Size.power c

theorem enough :
    D.fee (.compare x) ≤ fuel c C (read x.p).degree (read x.p).M := by
  apply (Nat.mul_le_mul_left 2 (x.size.cap c)).trans
  rw [pow_add, Nat.mul_comm (Size.rate c C + 512 + C), pow_mul, ← Nat.mul_assoc,
    ← Nat.mul_assoc]
  exact le_rfl

end GI.Auxiliary.SingleExponential.Recursion.Contract
