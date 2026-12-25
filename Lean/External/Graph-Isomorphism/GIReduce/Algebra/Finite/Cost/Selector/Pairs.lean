module

public import GIReduce.Algebra.Finite.Cost.Permutation.Tests
public import GITheory.Group.Blocks.Search

@[expose] public section

/-!
# Pair-list representation of an invariant relation

All action and equality operations are charged, including each pair
comparison during a membership scan. The list representation can
contain repetitions. Its interpretation as a finite set is used
only in the proofs.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open PermutationProgram

variable {G X α : Type*}

def any (f : α → Plan G X Bool) : List α → Plan G X Bool
  | [] => .done false
  | x::xs => (f x).bind fun b => if b then .done true else any f xs

def equalPair (x y : X × X) : Plan G X Bool :=
  (same x.1 y.1).bind fun a => (same x.2 y.2).bind fun b => .done (a && b)

def has (l : List (X × X)) (z : X × X) : Plan G X Bool :=
  any (equalPair z) l

def via (l : List (X × X)) (z : X × X) (y : X) : Plan G X Bool :=
  (has l (z.1,y)).bind fun a => (has l (y,z.2)).bind fun b => .done (a && b)

def image (l : List (X × X)) (z : X × X) (g : G) : Plan G X Bool :=
  (act z.1 g).bind fun x => (act z.2 g).bind fun y => has l (x,y)

variable [Group G] [DecidableEq G] [DecidableEq X] {ρ : RightAction G X}
    {f : α → Plan G X Bool} {h : α → Bool} {k : ℕ}

theorem any_spec (l : List α) (hf : ∀ a ∈ l, Computes ρ (f a) (h a) k) :
    Computes ρ (any f l) (l.any h) (l.length*k) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons a l ih =>
    rw [any,List.any_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hf
    refine head.bind ?_
    cases h a
    · exact ih tail
    · exact Computes.ret _ _ _

variable (ρ) (l : List (X × X)) (hl : l.length ≤ k)

theorem equalPair_spec (x y : X × X) :
    Computes ρ (equalPair x y) (decide (x = y)) 2 := by
  refine (Computes.same ρ _ _).bind (b := 1) ?_
  refine ((Computes.same ρ x.2 y.2).thenRet (decide (x.1 = y.1) && ·)).replace ?_
  simp [Prod.ext_iff]

include hl

theorem has_spec (z : X × X) :
    Computes ρ (has l z) (decide (z ∈ l.toFinset)) (k*2) := by
  refine ((any_spec l (fun t _ => equalPair_spec ρ z t)).relax (Nat.mul_le_mul_right _ hl)).replace ?_
  rw [Bool.eq_iff_iff]
  simp

theorem via_spec (z : X × X) (y : X) :
    Computes ρ (via l z y)
      (decide ((z.1,y) ∈ l.toFinset ∧ (y,z.2) ∈ l.toFinset)) (k*2+k*2) := by
  refine (has_spec ρ l hl _).bind ?_
  exact ((has_spec ρ l hl _).thenRet (decide ((z.1,y) ∈ l.toFinset) && ·)).replace (by simp)

theorem image_spec (z : X × X) (g : G) :
    Computes ρ (image l z g)
      (decide ((ρ.act z.1 g,ρ.act z.2 g) ∈ l.toFinset)) (1+(1+k*2)) := by
  refine (Computes.act ρ _ _).bind ?_
  refine (Computes.act ρ _ _).bind ?_
  exact has_spec ρ l hl _

end GI.FiniteAlgebra.Dispatch.Cost.Partition
