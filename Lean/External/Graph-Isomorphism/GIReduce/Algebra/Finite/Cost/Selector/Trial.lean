module

public import GIReduce.Algebra.Finite.Cost.Selector.Closure

@[expose] public section

/-!
# Trying a new identification of two labels

The test rejects a merger if the reflexive, symmetric, transitive
and invariant closure is the universal relation. The universality
test is itself a scan over the supplied label pairs.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X : Type*} (xs : List X) (s : List G)

def universal (l : List (X × X)) : Plan G X Bool := every (has l) (xs ×ˢ xs)

def universeUnits (b : ℕ) := b*b*(b*b*2)
def trialUnits (b g : ℕ) := b*b*2 + (closeUnits b g + universeUnits b)

variable [Fintype X]

def trial (l : List (X × X)) (z : X × X) : Plan G X Bool :=
  (has l z).bind fun old =>
  if old then .done false else
  (close xs s (z::l)).bind fun t =>
  (universal xs t).bind fun all => .done (!all)

def choose (l : List (X × X)) := search (trial xs s l) (xs ×ˢ xs)

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    {b g : ℕ} (hb : xs.length ≤ b) (hg : s.length ≤ g) (hx : ∀ x, x ∈ xs)
    (l : List (X × X)) (hl : l.length ≤ b*b)

include hb hx hl

theorem universal_spec :
    Computes ρ (universal xs l) (decide (l.toFinset = Finset.univ)) (universeUnits b) := by
  refine ((every_spec (xs ×ˢ xs) (fun t _ => has_spec ρ l hl t)).relax
    (Nat.mul_le_mul_right _ ((List.length_product ..).le.trans (Nat.mul_le_mul hb hb)))).replace ?_
  rw [Bool.eq_iff_iff,List.all_eq_true,decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => Finset.eq_univ_of_forall (fun t => h t ?_),fun h _ _ => h.symm ▸ Finset.mem_univ _⟩
  cases t
  exact List.mem_product.mpr ⟨hx _,hx _⟩

variable [Nonempty X]
include hg

theorem trial_spec (z : X × X) :
    Computes ρ (trial xs s l z)
      (decide (z ∉ l.toFinset ∧ Blocks.close ρ xs s (insert z l.toFinset) ≠ Finset.univ))
      (trialUnits b g) := by
  unfold trial trialUnits
  refine (has_spec ρ l hl z).bind ?_
  by_cases ho : z ∈ l.toFinset
  · simp only [ho,decide_true,ite_true,not_true_eq_false,false_and,decide_false]
    exact Computes.ret _ _ _
  · simp only [ho,decide_false,Bool.false_eq_true,ite_false,not_false_eq_true,true_and]
    refine (close_spec xs s ρ hb hg hx (z::l) (Nat.succ_le_succ hl)).bind ?_
    exact ((universal_spec xs ρ hb hx _ (close_length xs s ρ hb (z::l))).thenRet (!·)).replace
      (by rw [close_set xs s ρ hx,List.toFinset_cons]; simp)

theorem choose_spec :
    Computes ρ (choose xs s l) (Blocks.pick ρ xs s l.toFinset) (b*b*trialUnits b g) := by
  refine (search_spec (trial_spec xs s ρ hb hg hx l hl) (xs ×ˢ xs)).relax
    (Nat.mul_le_mul_right _ ?_)
  rw [List.length_product]
  exact Nat.mul_le_mul hb hb

end GI.FiniteAlgebra.Dispatch.Cost.Partition
