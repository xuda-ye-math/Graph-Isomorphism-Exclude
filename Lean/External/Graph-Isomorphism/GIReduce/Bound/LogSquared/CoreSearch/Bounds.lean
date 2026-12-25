module

public import GIReduce.Bound.LogSquared.CoreSearch.Stable

@[expose] public section

/-!
# Actual expansions are bounded by the final list, independently of the fuel
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Sift
variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X) (s : List G)

theorem walk_bounds (fuel : ℕ) (R : List G) :
    let z := walk ρ x s fuel R
    z.rounds + R.length ≤ z.reps.length + 1 ∧ z.peak ≤ z.reps.length ∧
      R.length ≤ z.reps.length := by
  induction fuel generalizing R with
  | zero => simp [walk]
  | succ k ih =>
    let T := Tables.Bounded.expandOnce ρ x s R
    have h := ih T
    simp only [walk]
    split
    · simp [add_comm]
    · rename_i hT
      change ¬ T.length ≤ R.length at hT
      change (walk ρ x s k T).rounds + 1 + R.length ≤ (walk ρ x s k T).reps.length + 1 ∧
        max R.length (walk ρ x s k T).peak ≤ (walk ρ x s k T).reps.length ∧
        R.length ≤ (walk ρ x s k T).reps.length
      dsimp only at h
      omega

theorem initial_bounds (fuel : ℕ) :
    let z := walk ρ x s fuel [1]
    z.rounds ≤ (stages ρ x s fuel).length ∧ z.peak ≤ (stages ρ x s fuel).length := by
  have h := walk_bounds ρ x s fuel [1]
  have he := ordered ρ x s fuel 0
  rw [Nat.zero_add,stages] at he
  dsimp only at h
  rw [he,List.length_singleton] at h
  exact ⟨Nat.le_of_succ_le_succ h.1,h.2.1⟩

end GI.LogSquared.Wide.CoreSearch
