module

public import GIReduce.Algebra.Finite.Cost.Permutation.Lists

@[expose] public section

/-!
# Orbit representatives, with one charge per elementary operation

After a suffix has been pruned, at most one representative per point
remains. This bounds each filtering pass by the action degree even when
the input list still contains repeated images.
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def letters (s : List G) : Plan G X (List G) :=
  (collect inv s).bind fun t => .done (s ++ t)

def expand (s l : List G) : Plan G X (List G) :=
  (letters s).bind fun a =>
  (gather (fun r => collect (mul r) a) l).bind fun t => .done (l ++ t)

def different (x : X) (r t : G) : Plan G X Bool :=
  (act x t).bind fun y => (act x r).bind fun z =>
  (same y z).bind fun e => .done (!e)

def prune (x : X) : List G → Plan G X (List G)
  | [] => .done []
  | r::l => (prune x l).bind fun a =>
    (select (different x r) a).bind fun t => .done (r::t)

def stages [One G] (x : X) (s : List G) : ℕ → Plan G X (List G)
  | 0 => .done [1]
  | i+1 => (stages x s i).bind fun l => (expand s l).bind (prune x)

def orbit [One G] [Fintype X] (x : X) (s : List G) : Plan G X (List G) :=
  stages x s (Fintype.card X)

def orbitRound (d a : ℕ) := a + d*(2*a) + d*(1+2*a)*(d*3)
def orbitUnits (d a : ℕ) := d*orbitRound d a

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X) (x : X)

theorem letters_spec (s : List G) :
    Computes ρ (letters s) (Sift.letters s) s.length := by
  simpa only [Nat.mul_one,Sift.letters,letters] using
    (collect_spec (Computes.inv ρ) s).thenRet (s ++ ·)

theorem expand_spec (s l : List G) :
    Computes ρ (expand s l) (Sift.expand s l) (s.length+l.length*(2*s.length)) := by
  refine (letters_spec ρ s).bind ?_
  simpa only [Nat.mul_one,Sift.letters_length,Sift.expand] using
    (gather_spec (fun r => collect_spec (Computes.mul ρ r) (Sift.letters s)) l).thenRet (l ++ ·)

theorem different_spec (r t : G) :
    Computes ρ (different x r t) (decide (ρ.act x t ≠ ρ.act x r)) 3 := by
  refine (Computes.act ρ _ _).bind (b := 2) ?_
  refine (Computes.act ρ _ _).bind (b := 1) ?_
  exact ((Computes.same ρ _ _).thenRet (!·)).replace (by simp)

variable [Fintype X]

theorem prune_spec (l : List G) :
    Computes ρ (prune x l) (Sift.prune ρ x l) (l.length*(Fintype.card X*3)) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons r l ih =>
    rw [prune,Sift.prune,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    have hl : (Sift.prune ρ x l).length ≤ Fintype.card X := by
      simpa only [List.length_map] using List.Nodup.length_le_card (Sift.prune_nodup ρ x l)
    exact ((select_spec (different_spec ρ x r) _).thenRet (r :: ·)).relax
      (Nat.mul_le_mul_right _ hl)

theorem stages_spec (s : List G) {a : ℕ} (ha : s.length ≤ a) (i : ℕ) :
    Computes ρ (stages x s i) (Sift.stages ρ x s i) (i*orbitRound (Fintype.card X) a) := by
  induction i with
  | zero => exact Computes.ret _ _ _
  | succ i ih =>
    rw [stages,Sift.stages,Nat.succ_mul]
    refine ih.bind ?_
    have hl : (Sift.stages ρ x s i).length ≤ Fintype.card X := by
      simpa only [List.length_map] using List.Nodup.length_le_card (Sift.stages_nodup ρ x s i)
    unfold orbitRound
    refine ((expand_spec ρ s _).relax
      (Nat.add_le_add ha (Nat.mul_le_mul hl (Nat.mul_le_mul_left 2 ha)))).bind ?_
    refine (prune_spec ρ x _).relax (Nat.mul_le_mul_right _ ?_)
    rw [Sift.expand_length]
    exact Nat.mul_le_mul hl (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ha) _)

theorem orbit_spec (s : List G) {a : ℕ} (ha : s.length ≤ a) :
    Computes ρ (orbit x s) (Sift.orbitReps ρ x s) (orbitUnits (Fintype.card X) a) :=
  stages_spec ρ x s ha _

end GI.FiniteAlgebra.PermutationProgram
