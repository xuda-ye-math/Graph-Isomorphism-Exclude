module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Frames

@[expose] public section

/-!
# A linear iteration budget for the ordered recursion
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

namespace Machine

variable {X : Type u} (M : Machine X) {r x : X}

/-- A child consumes one entry step and at most one plus twice its
fee in the subtree. The current frame needs one final return step. -/
def debt (xs : List X) := 2 * (xs.length + (xs.map M.fee).sum) + 1

theorem debt_le (x : X) : M.debt (M.children x) ≤ 2 * M.fee x + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (M.pays x)) 1

variable {M}

def Trail.debt {x : X} (s : M.Trail r x) : ℕ := match s with
  | .root => 0
  | .push _ rest _ t => M.debt rest + t.debt

def remaining : Option (M.Frame r) → ℕ
  | none => 0
  | some s => M.debt s.todo + s.trail.debt

theorem Trail.resume_debt (t : M.Trail r x) : remaining t.resume = t.debt := by
  cases t <;> rfl

theorem decreases (s : M.Frame r) : remaining s.enter < remaining (some s) := by
  cases s with
  | mk x seen todo cut trail =>
    cases todo with
    | nil =>
      change remaining trail.resume < 1 + trail.debt
      rw [Trail.resume_debt]
      omega
    | cons y ys =>
      change M.debt (M.children y) + (M.debt ys + trail.debt) <
        M.debt (y :: ys) + trail.debt
      have h := M.debt_le y
      unfold debt at *
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem finishes (n : ℕ) (s : Option (M.Frame r)) (h : remaining s ≤ n) :
    (M.advance^[n]) s = none := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some f => simp only [remaining,debt] at h; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    cases s with
    | none => exact Nat.zero_le _
    | some f => exact Nat.le_of_lt_succ ((decreases f).trans_le h)

theorem enough (M : Machine X) (r : X) {n : ℕ} (h : M.fee r ≤ n) :
    (M.advance^[2*n+1]) (M.start r) = none := by
  apply finishes
  exact (M.debt_le r).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1)

theorem Trail.bound (t : M.Trail r x) : M.fee x ≤ M.fee r := by
  induction t with
  | root => exact le_rfl
  | @push x y seen rest cut prev ih =>
    have h := M.pays x
    rw [cut,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at h
    omega

end Machine
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

