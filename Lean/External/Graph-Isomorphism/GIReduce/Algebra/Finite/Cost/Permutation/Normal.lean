module

public import GIReduce.Algebra.Finite.Cost.Permutation.Compress

@[expose] public section

/-!
# Normal closure using only the permutation service
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*} [Fintype X]

def normalStages [One G] (xs : List X) (s t : List G) : ℕ → Plan G X (List G)
  | 0 => compress xs t
  | i+1 => (normalStages xs s t i).bind fun u =>
    (conjugates s u).bind (compress xs)

def normal [One G] (xs : List X) (s t : List G) :=
  normalStages xs s t (Fintype.card X * Fintype.card X)

def normalRate (d b a : ℕ) :=
  conjugateUnits a (d*d) + (d*d+2*a*(d*d))*compressionRate d b
def normalUnits (d b a k : ℕ) := k*compressionRate d b + (d*d)*normalRate d b a

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    (hf : Function.Injective ρ.toPerm) (xs : List X) (hx : ∀ x, x ∈ xs)
    {a b k : ℕ}

include hf hx in
theorem normalStages_spec (hb : xs.length ≤ b) (s t : List G)
    (ha : s.length ≤ a) (hk : t.length ≤ k) (i : ℕ) :
    let d := Fintype.card X
    Computes ρ (normalStages xs s t i) (NormalList.stages ρ xs s t i)
      (k*compressionRate d b + i*normalRate d b a) := by
  dsimp only
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact (compress_spec ρ hf xs hx hb t).relax (Nat.mul_le_mul_right _ hk)
  | succ i ih =>
    have ht := NormalList.length_le ρ xs s t hf hx i
    rw [Nat.card_eq_fintype_card] at ht
    rw [normalStages,NormalList.stages,Nat.succ_mul,← Nat.add_assoc]
    refine ih.bind ?_
    refine (conjugates_spec ρ s _ ha ht).bind ?_
    refine (compress_spec ρ hf xs hx hb _).relax (Nat.mul_le_mul_right _ ?_)
    rw [NormalList.expand_length]
    exact Nat.add_le_add ht (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) ht)

include hf hx in
theorem normal_spec (hb : xs.length ≤ b) (s t : List G)
    (ha : s.length ≤ a) (hk : t.length ≤ k) :
    Computes ρ (normal xs s t) (NormalList.compute ρ xs s t)
      (normalUnits (Fintype.card X) b a k) :=
  normalStages_spec ρ hf xs hx hb s t ha hk _

end GI.FiniteAlgebra.PermutationProgram
