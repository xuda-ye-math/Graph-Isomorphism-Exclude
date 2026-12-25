module

public import GIReduce.LogSquared.Positions.TreeDualDetectAtoms

@[expose] public section

/-! # The first eligible scalar row as a module over the operator algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Linear Module
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V))

variable (A : Subgroup G) (t : Flag.Index F V) (e : ∃ U, Good σ A U)

theorem represented :
    ∃ W : Submodule (Family.algebra σ) V,
      W.restrictScalars F = t.select (Good σ A) e :=
  Clifford.invariant_algebra _ (t.valid (Good σ A) e).1.1.1

def pickedAtom := (represented σ A t e).choose

theorem picked_eq :
    (pickedAtom σ A t e).restrictScalars F = t.select (Good σ A) e :=
  (represented σ A t e).choose_spec

theorem picked_spec : IsAtom (pickedAtom σ A t e) ∧
    (onPart σ (pickedAtom σ A t e)).comp A.subtype ≠ 1 := by
  rw [← good_iff,picked_eq]
  exact t.valid (Good σ A) e

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
