module

public import GITheory.Vector.Selection.Family
public import GITheory.Position.Batches.Mixed.Choose

@[expose] public section

/-!
# A discrete entropy bound on all subsets up to quota b

The sum of the first b binomial coefficients is bounded by a single
coefficient with b extra positions. Padding costs only one unit in
the ratio between the upper degree threshold and the quota.
-/

namespace GI.Selection

open Tables.Subset

variable {Y : Type*} [DecidableEq Y]

theorem all_choices (xs : List Y) (b : ℕ) : (choices xs b).length ≤ 2^xs.length := by
  induction xs generalizing b with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [List.length_cons]
    cases b with
    | zero => exact Nat.one_le_pow _ _ (by decide)
    | succ b =>
      rw [choices,List.length_append,List.length_map,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

theorem padded (xs : List Y) (b : ℕ) : (choices xs b).length ≤ (xs.length+b).choose b := by
  induction xs generalizing b with
  | nil => simp [choices]
  | cons x xs ih =>
    cases b with
    | zero => simp [choices]
    | succ b =>
      rw [choices,List.length_append,List.length_map,List.length_cons,
        Nat.succ_add,Nat.choose_succ_succ,Nat.add_comm ((xs.length+b.succ).choose b)]
      exact Nat.add_le_add (ih _) ((ih b).trans (Nat.choose_le_choose _ (Nat.le_succ _)))

theorem quota_ratio {d b u : ℕ} (h : d ≤ b*u) : Site.quota d b ≤ (4*(u+1))^b := by
  have h' := padded (List.finRange d) b
  rw [List.length_finRange] at h'
  exact h'.trans (Position.Batches.Mixed.choose_le (by rw [Nat.mul_succ]; omega))

theorem quota_full (d b : ℕ) : Site.quota d b ≤ 2^d := by
  simpa only [Site.quota,List.length_finRange] using all_choices (List.finRange d) b

end GI.Selection
