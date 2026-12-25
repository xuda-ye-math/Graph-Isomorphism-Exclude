module

public import Isomorphism.LogSquared.WideRAM.Flags

@[expose] public section

/-!
# Which failure sends the traversal into the residual solver?
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.Faithful GI.Faithful.Ordinary
variable {n : ℕ} {j : Internal n} (F : Frame j) (c : Rules) (w p : ℕ) (hd : 5 ≤ n)

theorem too_large (h : ¬ Origin.pureTest F = true)
    (ht : ¬ Origin.count j + 1 ≤ Origin.allowance F c hd) :
    Origin.choose F c w p hd = none := by
  rw [Origin.choose, dite_eq_right h, dite_eq_right ht]

theorem not_separated (h : ¬ Origin.pureTest F = true)
    (ht : Origin.count j + 1 ≤ Origin.allowance F c hd) (he : ¬ Origin.separates j F) :
    Origin.choose F c w p hd = none := by
  rw [Origin.choose, dite_eq_right h, dite_eq_left ht, dite_eq_right he]

theorem gate_failed :
    Origin.Residual F c hd ↔ ¬ Origin.pureTest F = true ∧
      ¬ (Origin.count j + 1 ≤ Origin.allowance F c hd ∧ Origin.separates j F) := by
  rw [← Origin.failure F c 0 0 hd]
  by_cases h : Origin.pureTest F = true
  · simp [Origin.choose, h]
  by_cases ht : Origin.count j + 1 ≤ Origin.allowance F c hd
  · by_cases he : Origin.separates j F <;> simp [Origin.choose, h, ht, he]
  simp [Origin.choose, h, ht]

end GI.LogSquared.Wide.Wire
