module

public import GIReduce.Algebra.Finite.Cost.Permutation.Missing

@[expose] public section

/-!
# Elementary operation bound for strong generators

The current number of generators plus remaining fuel is nonincreasing.
At each Schreier test all generators belong to a filtered sublist of
that current list. All bounds allow repeated points in the base.
-/

namespace GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*}

def repairLevel [One G] [Fintype X] (x : X) (xs : List X) (s : List G) :
    Plan G X (List G × Option G) :=
  (fixing x s).bind fun t =>
  (stabilizer x s).bind fun l =>
  (scan xs t l).bind fun r => .done (t,r)

def repair [One G] [Fintype X] : List X → List G → Plan G X (Option G)
  | [], _ => .done none
  | x::xs,s => (repairLevel x xs s).bind fun r =>
    match r.2 with
    | some g => .done (some g)
    | none => repair xs r.1

def rebuild [One G] [Fintype X] (xs : List X) : ℕ → List G → Plan G X (List G)
  | 0, s => .done s
  | k+1, s => (repair xs s).bind fun r =>
    match r with
    | none => .done s
    | some g => rebuild xs k (g::s)

def strongList [One G] [Fintype X] (xs : List X) (s : List G) : Plan G X (List G) :=
  rebuild xs (xs.length * Fintype.card X + 1) s

def levelUnits (d b a : ℕ) := a*2+(stabUnits d a + (d*(2*a))*(b*lowerUnits d a))
def repairUnits (d b a : ℕ) := b*levelUnits d b a
def reserve (d b a : ℕ) := a+(b*d+1)
def strongUnits (d b a : ℕ) := (b*d+1)*repairUnits d b (reserve d b a)

variable [Group G] [DecidableEq G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
    {a b : ℕ}

theorem repairLevel_spec (x : X) (xs : List X) (hb : xs.length ≤ b) (s : List G)
    (ha : s.length ≤ a) : Computes ρ (repairLevel x xs s)
      (Sift.fixing ρ x s,Sift.scan ρ xs (Sift.fixing ρ x s) (Sift.stabilizerList ρ x s))
      (levelUnits (Fintype.card X) b a) := by
  refine (fixing_spec ρ x s ha).bind ?_
  refine (stabilizer_spec ρ x s ha).bind ?_
  have ht := (Sift.fixing_length ρ x s).trans ha
  have hl := (Sift.stabilizerList_length ρ x s).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 ha))
  exact (scan_spec ρ xs _ _ ht hb hl).thenRet (Sift.fixing ρ x s,·)

theorem repair_spec (xs : List X) (hb : xs.length ≤ b) (s : List G) (ha : s.length ≤ a) :
    Computes ρ (repair xs s) (Sift.repair ρ xs s)
      (xs.length*levelUnits (Fintype.card X) b a) := by
  induction xs generalizing s with
  | nil => exact Computes.ret _ _ _
  | cons x xs ih =>
    have ht := (Nat.le_succ xs.length).trans hb
    rw [repair,Sift.repair,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (repairLevel_spec ρ x xs ht s ha).bind ?_
    dsimp only
    cases Sift.scan ρ xs (Sift.fixing ρ x s) (Sift.stabilizerList ρ x s)
    · exact ih ht _ ((Sift.fixing_length ρ x s).trans ha)
    · exact Computes.ret _ _ _

theorem rebuild_spec (xs : List X) (hb : xs.length ≤ b) (k : ℕ) (s : List G)
    (ha : s.length+k ≤ a) :
    Computes ρ (rebuild xs k s) (Sift.rebuild ρ xs k s)
      (k*repairUnits (Fintype.card X) b a) := by
  induction k generalizing s with
  | zero => exact Computes.ret _ _ _
  | succ k ih =>
    rw [rebuild,Sift.rebuild,Nat.succ_mul,Nat.add_comm]
    refine ((repair_spec ρ xs hb s (show s.length ≤ a by omega)).relax
      (Nat.mul_le_mul_right _ hb)).bind ?_
    cases Sift.repair ρ xs s with
    | none => exact Computes.ret _ _ _
    | some r => exact ih (r::s) (by rw [List.length_cons]; omega)

theorem strong_spec (xs : List X) (hb : xs.length ≤ b) (s : List G) (ha : s.length ≤ a) :
    Computes ρ (strongList xs s) (Sift.strongList ρ xs s) (strongUnits (Fintype.card X) b a) := by
  have hk := Nat.add_le_add_left (Nat.mul_le_mul_right (Fintype.card X) hb) 1
  rw [Nat.add_comm 1,Nat.add_comm 1] at hk
  exact (rebuild_spec ρ xs hb _ s (Nat.add_le_add ha hk)).relax (Nat.mul_le_mul_right _ hk)

end GI.FiniteAlgebra.PermutationProgram
