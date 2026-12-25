module

public import GIReduce.Algebra.Finite.Cost.Permutation.Strip

@[expose] public section

/-!
# Membership, pointwise stabilizers, and recovery on a prefix
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*} [Fintype X]

def member [One G] (xs : List X) (s : List G) (g : G) : Plan G X Bool :=
  (strongList xs s).bind fun t => (strip xs t g).bind fun h => equal h 1

def pointwise [One G] (xs ys : List X) (s : List G) : Plan G X (List G) :=
  (strongList (xs ++ ys) s).bind (fixMany xs)

def recover [One G] (xs ys : List X) (s : List G) (g : G) : Plan G X G :=
  (strongList (xs ++ ys) s).bind fun t => (strip xs t g).bind fun h =>
  (inv h).bind fun r => mul r g

def memberUnits (d b a : ℕ) := strongUnits d b a + (b*stripRate d (reserve d b a)+1)
def pointwiseUnits (d b a : ℕ) := strongUnits d b a + b*(reserve d b a*2)
def recoverUnits (d b a : ℕ) := strongUnits d b a + (b*stripRate d (reserve d b a)+2)

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X) {a b : ℕ}

theorem member_spec (xs : List X) (hb : xs.length ≤ b) (s : List G) (ha : s.length ≤ a)
    (g : G) : Computes ρ (member xs s g) (Sift.fastMember ρ xs s g)
      (memberUnits (Fintype.card X) b a) := by
  refine (strong_spec ρ xs hb s ha).bind ?_
  have ht := strong_length ρ xs hb s ha
  refine ((strip_spec ρ xs _ ht g).relax (Nat.mul_le_mul_right _ hb)).bind ?_
  rw [strip_eq]
  exact Computes.equal ρ _ _

theorem pointwise_spec (xs ys : List X) (hb : xs.length+ys.length ≤ b)
    (s : List G) (ha : s.length ≤ a) :
    Computes ρ (pointwise xs ys s) (Sift.fastPointwise ρ xs ys s)
      (pointwiseUnits (Fintype.card X) b a) := by
  have h := (List.length_append (as := xs) (bs := ys)).le.trans hb
  refine (strong_spec ρ _ h s ha).bind ?_
  have ht := strong_length ρ _ h s ha
  exact (fixMany_spec ρ xs _ ht).relax (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans hb))

theorem recover_spec (xs ys : List X) (hb : xs.length+ys.length ≤ b)
    (s : List G) (ha : s.length ≤ a) (g : G) :
    Computes ρ (recover xs ys s g) (Sift.recover ρ xs ys s g)
      (recoverUnits (Fintype.card X) b a) := by
  have h := (List.length_append (as := xs) (bs := ys)).le.trans hb
  refine (strong_spec ρ _ h s ha).bind ?_
  have ht := strong_length ρ _ h s ha
  have h₁ := (Nat.le_add_right _ _).trans hb
  refine ((strip_spec ρ xs _ ht g).relax (Nat.mul_le_mul_right _ h₁)).bind ?_
  refine (Computes.inv ρ _).bind (b := 1) ?_
  exact Computes.mul ρ _ _

end GI.FiniteAlgebra.PermutationProgram
