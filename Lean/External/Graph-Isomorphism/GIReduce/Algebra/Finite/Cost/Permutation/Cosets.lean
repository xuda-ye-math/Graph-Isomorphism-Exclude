module

public import GIReduce.Algebra.Finite.Cost.Permutation.Membership
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Comparing cosets through a charged subgroup membership test

Keep representatives in the cover. A comparison costs a product,
an inversion and a single call of the supplied membership procedure.
No quotient elements need to be constructed to run this dialogue.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open Position.Batches

variable {G X : Type*} (check : G → Plan G X Bool)

def sameCoset (r t : G) : Plan G X Bool := (remove t r).bind check

def distinct (r t : G) : Plan G X Bool :=
  (sameCoset check r t).bind fun e => .done (!e)

def cosetPrune : List G → Plan G X (List G)
  | [] => .done []
  | r::l => (cosetPrune l).bind fun a =>
    (select (distinct check r) a).bind fun t => .done (r::t)

def compareUnits (k : ℕ) := 2+k
def pruneUnits (n k : ℕ) := n*(n*compareUnits k)

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (K : Subgroup G) (m : G → Bool) (hm : ∀ g, m g = true ↔ g ∈ K)
    {k : ℕ} (hc : ∀ g, Computes ρ (check g) (m g) k)

include hm hc

theorem sameCoset_spec (r t : G) :
    let _ := cosetEq K m hm
    let z := (cosets K).act (QuotientGroup.mk 1)
    Computes ρ (sameCoset check r t) (decide (z t = z r)) (compareUnits k) := by
  intro inst z
  refine (remove_spec ρ t r).bind ?_
  refine (hc _).replace ?_
  rw [Bool.eq_iff_iff,decide_eq_true_eq,hm]
  exact (cosets_iff K _ _).symm

theorem distinct_spec (r t : G) :
    let _ := cosetEq K m hm
    let z := (cosets K).act (QuotientGroup.mk 1)
    Computes ρ (distinct check r t) (decide (z t ≠ z r)) (compareUnits k) :=
  ((sameCoset_spec check ρ K m hm hc r t).thenRet (!·)).replace (by simp)

theorem cosetPrune_spec (l : List G) {n : ℕ} (hn : l.length ≤ n) :
    let _ := cosetEq K m hm
    Computes ρ (cosetPrune check l) (Sift.prune (cosets K) (QuotientGroup.mk 1) l)
      (l.length*(n*compareUnits k)) := by
  let _ := cosetEq K m hm
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons r l ih =>
    have ht := (Nat.le_succ l.length).trans hn
    dsimp only
    rw [cosetPrune,Sift.prune,List.length_cons,Nat.succ_mul]
    refine (ih ht).bind ?_
    have hd := (Sift.prune_sublist (cosets K) (QuotientGroup.mk 1) l).length_le.trans ht
    exact ((select_spec (distinct_spec check ρ K m hm hc r) _).thenRet (r::·)).relax
      (Nat.mul_le_mul_right _ hd)

end GI.FiniteAlgebra.PermutationProgram
