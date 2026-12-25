module

public import GIReduce.Algebra.Finite.Cost.Permutation.Normal
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Commutators and derived subgroups

The previous list is computed once at a successor stage. Its compressed
length bounds both factors in the list of commutators.
-/

namespace GI.FiniteAlgebra.PermutationProgram

open scoped commutatorElement

variable {G X : Type*}

def comm (g h : G) : Plan G X G :=
  (conjugate g h).bind fun k => remove k h

def comms (s t : List G) : Plan G X (List G) :=
  gather (fun g => collect (comm g) t) s

def derived [One G] [Fintype X] (xs : List X) (s : List G) : ℕ → Plan G X (List G)
  | 0 => compress xs s
  | i+1 => (derived xs s i).bind fun u =>
    (comms u u).bind (normal xs s)

def derivedRate (d b a : ℕ) :=
  (d*d)*((d*d)*5) + normalUnits d b a (d*d*(d*d))
def derivedUnits (d b a i : ℕ) := a*compressionRate d b + i*derivedRate d b a

variable [Group G] [DecidableEq G] [DecidableEq X] (ρ : RightAction G X)
    {a b k : ℕ}

theorem comm_spec (g h : G) : Computes ρ (comm g h) ⁅g,h⁆ 5 := by
  refine (conjugate_spec ρ g h).bind (b := 2) ?_
  exact remove_spec ρ _ _

theorem comms_spec (s t : List G) (ha : s.length ≤ a) (hk : t.length ≤ k) :
    Computes ρ (comms s t) (NormalList.commutators s t) (a*(k*5)) :=
  (gather_spec (fun g => collect_spec (comm_spec ρ g) t) s).relax
    (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hk))

variable [Fintype X] (hf : Function.Injective ρ.toPerm) (xs : List X)
    (hx : ∀ x, x ∈ xs)

include hf hx in
theorem derived_spec (hb : xs.length ≤ b) (s : List G) (ha : s.length ≤ a) (i : ℕ) :
    Computes ρ (derived xs s i) (NormalList.derived ρ xs s i)
      (derivedUnits (Fintype.card X) b a i) := by
  unfold derivedUnits
  induction i with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact (compress_spec ρ hf xs hx hb s).relax (Nat.mul_le_mul_right _ ha)
  | succ i ih =>
    have ht := NormalList.derived_length ρ xs s hf hx i
    have hl := NormalList.derived_working_length ρ xs s hf hx i
    rw [Nat.card_eq_fintype_card] at ht hl
    rw [derived,NormalList.derived,Nat.succ_mul,← Nat.add_assoc]
    refine ih.bind ?_
    refine (comms_spec ρ _ _ ht ht).bind ?_
    exact normal_spec ρ hf xs hx hb s _ ha hl

end GI.FiniteAlgebra.PermutationProgram
