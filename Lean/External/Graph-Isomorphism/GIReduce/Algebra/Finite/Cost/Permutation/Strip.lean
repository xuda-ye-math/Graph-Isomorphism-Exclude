module

public import GIReduce.Algebra.Finite.Cost.Permutation.Rebuild

@[expose] public section

/-!
# Prefix stripping and filtering strong generators
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def fixMany : List X → List G → Plan G X (List G)
  | [],s => .done s
  | x::xs,s => (fixing x s).bind (fixMany xs)

def stripLevel [One G] [Fintype X] (x : X) (s : List G) (g : G) :
    Plan G X (List G × G) :=
  (fixing x s).bind fun t => (orbit x s).bind fun R =>
  (residual x R g).bind fun h => .done (t,h)

def strip [One G] [Fintype X] : List X → List G → G → Plan G X G
  | [],_,g => .done g
  | x::xs,s,g => (stripLevel x s g).bind fun z => strip xs z.1 z.2

def stripRate (d a : ℕ) := a*2 + (orbitUnits d a + residualUnits d)

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (xs : List X) {a b : ℕ}

theorem fixMany_spec (s : List G) (ha : s.length ≤ a) :
    Computes ρ (fixMany xs s) (Sift.fixMany ρ xs s) (xs.length*(a*2)) := by
  induction xs generalizing s with
  | nil => exact Computes.ret _ _ _
  | cons x xs ih =>
    rw [fixMany,Sift.fixMany,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (fixing_spec ρ x s ha).bind ?_
    exact ih _ ((Sift.fixing_length ρ x s).trans ha)

variable [Fintype X]

omit [DecidableEq G] in
theorem strong_length (hb : xs.length ≤ b) (s : List G) (ha : s.length ≤ a) :
    (Sift.strongList ρ xs s).length ≤ reserve (Fintype.card X) b a := by
  have h (k : ℕ) (t : List G) : (Sift.rebuild ρ xs k t).length ≤ t.length+k := by
    induction k generalizing t with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Sift.rebuild]
      cases Sift.repair ρ xs t with
      | none => exact Nat.le_add_right _ _
      | some r => simpa only [List.length_cons,Nat.succ_add] using! ih (r::t)
  exact (h _ _).trans (Nat.add_le_add ha (Nat.succ_le_succ (Nat.mul_le_mul_right _ hb)))

theorem stripLevel_spec (x : X) (s : List G) (ha : s.length ≤ a) (g : G) :
    Computes ρ (stripLevel x s g)
      (Sift.fixing ρ x s,Sift.residual ρ x (Sift.orbitReps ρ x s) g)
      (stripRate (Fintype.card X) a) := by
  refine (fixing_spec ρ x s ha).bind ?_
  refine (orbit_spec ρ x s ha).bind ?_
  exact (residual_spec ρ x _ (Sift.orbitReps_length ρ x s) g).thenRet (Sift.fixing ρ x s,·)

theorem strip_spec (s : List G) (ha : s.length ≤ a) (g : G) :
    Computes ρ (strip xs s g) (Sift.strip ρ xs s g)
      (xs.length*stripRate (Fintype.card X) a) := by
  induction xs generalizing s g with
  | nil => exact Computes.ret _ _ _
  | cons x xs ih =>
    rw [strip,Sift.strip,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (stripLevel_spec ρ x s ha g).bind ?_
    exact ih _ ((Sift.fixing_length ρ x s).trans ha) _

omit [DecidableEq G] in
theorem strip_eq (s : List G) (g : G) :
    Sift.strip ρ xs s g = Sift.sift ρ (Sift.tentative ρ xs s) g := by
  induction xs generalizing s g with
  | nil => rfl
  | cons x xs ih => rw [Sift.strip,Sift.tentative,Sift.sift,ih]

end GI.FiniteAlgebra.PermutationProgram
