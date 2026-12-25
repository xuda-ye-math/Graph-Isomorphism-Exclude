module

public import GIReduce.Algebra.Finite.Cost.Permutation.Cosets

@[expose] public section

/-!
# Bounded search for right coset representatives

The cap limits both the stored list and the remaining number of
expansion rounds. The dialogue is exact even if the true index
exceeds the cap. Its charge makes no faithfulness assumption.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open Position.Batches

variable {G X : Type*} (check : G → Plan G X Bool)

def more (s r : List G) : Plan G X (List G) :=
  (expand s r).bind (cosetPrune check)

def capped (s : List G) (cap : ℕ) : ℕ → List G → Plan G X (Option (List G))
  | 0,_ => .done none
  | i+1,r => (more check s r).bind fun t =>
    if t.length ≤ r.length then .done (some r)
    else if t.length ≤ cap then capped s cap i t
    else .done none

def transversal [One G] (s : List G) (cap : ℕ) : Plan G X (List G) :=
  (capped check s cap cap [1]).bind fun l => .done (l.getD [])

def moreUnits (a c k : ℕ) :=
  a+c*(2*a) + pruneUnits (c*(1+2*a)) k

def transversalUnits (a c k : ℕ) := c*moreUnits a (c+1) k

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (K : Subgroup G) (m : G → Bool) (hm : ∀ g, m g = true ↔ g ∈ K)
    {k a c : ℕ} (hc : ∀ g, Computes ρ (check g) (m g) k)
    (s : List G) (ha : s.length ≤ a)

include hm hc ha

theorem more_spec (r : List G) (hr : r.length ≤ c) :
    let _ := cosetEq K m hm
    Computes ρ (more check s r) (Tables.Bounded.expandOnce (cosets K) (QuotientGroup.mk 1) s r)
      (moreUnits a c k) := by
  intro inst
  refine ((expand_spec ρ s r).relax
    (Nat.add_le_add ha (Nat.mul_le_mul hr (Nat.mul_le_mul_left 2 ha)))).bind ?_
  have hl : (Sift.expand s r).length ≤ c*(1+2*a) := by
    rw [Sift.expand_length]
    exact Nat.mul_le_mul hr (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ha) _)
  exact (cosetPrune_spec check ρ K m hm hc _ hl).relax (Nat.mul_le_mul_right _ hl)

theorem capped_spec (cap : ℕ) (hcap : cap ≤ c) (i : ℕ) (r : List G) (hr : r.length ≤ c+1) :
    let _ := cosetEq K m hm
    Computes ρ (capped check s cap i r) (Tables.Bounded.search (cosets K)
      (QuotientGroup.mk 1) s cap i r) (i*moreUnits a (c+1) k) := by
  intro inst
  induction i generalizing r with
  | zero => exact Computes.ret _ _ _
  | succ i ih =>
    rw [capped,Tables.Bounded.search,Nat.succ_mul,Nat.add_comm]
    refine (more_spec check ρ K m hm hc s ha r hr).bind ?_
    split
    · exact Computes.ret _ _ _
    split
    · rename_i h
      exact ih _ (h.trans (Nat.le_succ_of_le hcap))
    · exact Computes.ret _ _ _

theorem transversal_spec (cap : ℕ) (hcap : cap ≤ c) :
    Computes ρ (transversal check s cap) (tails K m hm s cap)
      (transversalUnits a c k) :=
  ((capped_spec check ρ K m hm hc s ha cap hcap cap [1]
    (Nat.succ_le_succ (Nat.zero_le _))).thenRet (·.getD [])).relax (Nat.mul_le_mul_right _ hcap)

end GI.FiniteAlgebra.PermutationProgram
