module

public import GITheory.Bound.Layers.Orbit
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Stopping ordered orbit search at the first stable round
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Sift
variable {G X : Type} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X) (s : List G)

structure Scan (G : Type) where
  reps : List G
  rounds : ℕ
  peak : ℕ

/-- The input fuel is only a safety limit. A stable prefix incurs no later rounds. -/
def walk : ℕ → List G → Scan G
  | 0, R => ⟨R,0,R.length⟩
  | fuel + 1, R =>
    let T := Tables.Bounded.expandOnce ρ x s R
    if T.length ≤ R.length then ⟨R,1,R.length⟩
    else
      let z := walk fuel T
      ⟨z.reps,z.rounds+1,max R.length z.peak⟩

theorem stationary (n : ℕ) (h : stages ρ x s (n+1) = stages ρ x s n) (k : ℕ) :
    stages ρ x s (n+k) = stages ρ x s n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,stages,ih]
    exact h

theorem ordered (fuel n : ℕ) :
    (walk ρ x s fuel (stages ρ x s n)).reps = stages ρ x s (n+fuel) := by
  induction fuel generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [walk]
    dsimp only
    split
    · rename_i h
      exact (stationary ρ x s n
        ((stages_extend ρ x s (Nat.le_succ n)).sublist.eq_of_length_le h).symm (k+1)).symm
    · rw [show n+k.succ = (n+1)+k by omega]
      exact ih (n+1)

end GI.LogSquared.Wide.CoreSearch
