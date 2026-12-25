module

public import GITheory.FPT.Scale
public import GITheory.Group.Height.Outer.Catalog

@[expose] public section

/-!
# Local outer payments with a variable minimum volume

The original height estimates are used unchanged at threshold `2^64`.
Only the passage to the common minimum for all models depends on the catalog.
-/

namespace GI.Height.OuterBudget

open GI.CFSG

/-- A single action budget works for every subgroup of the outer group. -/
def LowAt (b : ℕ) (T : Type) [Group T] [Finite T] : Prop :=
  ∃ e : ℕ, e^2 ≤ 256 * max b (volume T) ∧ Fits T e

variable {T : Type} [Group T] [Finite T] {b c t : ℕ}

theorem LowAt.mono (h : LowAt b T) (hbc : b ≤ c) : LowAt c T := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, he.trans (Nat.mul_le_mul_left _ (max_le_max hbc le_rfl)), hf⟩

theorem Low.at_floor (h : Low T) : LowAt Scale.floor T :=
  LowAt.mono (b := 2^64) h Scale.floor_ge

theorem LowAt.at_volume (h : LowAt b T) (ht : b ≤ t) (hv : volume T ≤ t) :
    ∃ e : ℕ, e^2 ≤ 256*t ∧ Fits T e := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, he.trans (Nat.mul_le_mul_left _ (max_le ht hv)), hf⟩

/-- The internal estimate passed to the height proof. -/
def EstimatesAt (b : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T], LowAt b T

theorem Estimates.at_floor (h : Estimates) : EstimatesAt Scale.floor :=
  fun T _ _ _ _ => (h T).at_floor

end GI.Height.OuterBudget
