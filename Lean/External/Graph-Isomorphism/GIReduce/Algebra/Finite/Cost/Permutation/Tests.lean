module

public import GIReduce.Algebra.Finite.Cost.Permutation.Small

@[expose] public section

/-!
# Tests whose charges are bounded only on the supplied input list
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X α : Type*}

def every (f : α → Plan G X Bool) : List α → Plan G X Bool
  | [] => .done true
  | a::l => (f a).bind fun b => if b then every f l else .done false

variable [Group G] [DecidableEq G] [DecidableEq X] {ρ : RightAction G X}
    {f : α → Plan G X Bool} {h : α → Bool} {k : ℕ}

theorem every_spec (l : List α) (hf : ∀ a ∈ l, Computes ρ (f a) (h a) k) :
    Computes ρ (every f l) (l.all h) (l.length*k) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [every,List.all_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hf
    refine head.bind ?_
    cases h a
    · exact Computes.ret _ _ _
    · exact ih tail

theorem search_in_spec (l : List α) (hf : ∀ a ∈ l, Computes ρ (f a) (h a) k) :
    Computes ρ (search f l) (l.find? h) (l.length*k) := by
  unfold search
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [first,List.find?_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hf
    refine (head.thenRet (fun b => if b then some a else none)).bind ?_
    cases h a
    · exact ih tail
    · exact Computes.ret _ _ _

variable [Fintype X]

theorem contains_spec (ρ : RightAction G X) (xs : List X) (s t : List G)
    {b a m : ℕ} (hb : xs.length ≤ b) (ha : s.length ≤ a) (hm : t.length ≤ m) :
    Computes ρ (every (member xs s) t) (t.all (Sift.fastMember ρ xs s))
      (m*memberUnits (Fintype.card X) b a) :=
  (every_spec t (fun g _ => member_spec ρ xs hb s ha g)).relax (Nat.mul_le_mul_right _ hm)

end GI.FiniteAlgebra.PermutationProgram
