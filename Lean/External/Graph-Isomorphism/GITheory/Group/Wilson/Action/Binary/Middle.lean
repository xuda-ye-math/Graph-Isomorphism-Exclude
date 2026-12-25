module

public import GITheory.Group.Wilson.Action.Binary.Action

@[expose] public section

/-!
# The intermediate factors for the twenty-eight positive pairs

A list records the intermediate root generators, in product order.
For a short group a repetition twice gives the central element, and
three repetitions give the inverse generator. An omitted pair has
trivial commutator.
-/

namespace GI.Wilson.Binary

def middle : ℕ → ℕ → List (Fin 16)
  | 0, 2 => [1]
  | 0, 3 => [2,2]
  | 0, 5 => [2,2,3,4,4]
  | 0, 6 => [1,2,2,2,4,5]
  | 0, 7 => [1,2,2,3,4,5,6,6,6]
  | 1, 4 => [2,2]
  | 1, 6 => [2,2,3,4,4]
  | 1, 7 => [3,5]
  | 2, 4 => [3]
  | 2, 5 => [4,4]
  | 2, 7 => [4,4,5,6,6]
  | 3, 6 => [4,4]
  | 4, 6 => [5]
  | 4, 7 => [6,6]
  | _, _ => []

def lift (j : Fin 8) : Fin 16 := ⟨j.val,by omega⟩

def Check (i j : Fin 16) : Prop :=
  matrix [i,j] = matrix (middle i.val j.val ++ [j,i])

theorem between (i j k : Fin 16) (hk : k ∈ middle i.val j.val) : i < k ∧ k < j := by
  unfold middle at hk
  split at hk <;> simp at hk <;> omega

end GI.Wilson.Binary
