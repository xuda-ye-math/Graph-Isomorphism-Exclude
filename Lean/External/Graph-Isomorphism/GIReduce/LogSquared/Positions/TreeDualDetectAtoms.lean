module

public import GIReduce.LogSquared.Positions.TreeDualDetectRecognition
public import GIReduce.LogSquared.Positions.TreeDualFlagRows

@[expose] public section

/-! # Recognizing simple submodules in the scalar subspace list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Linear Module
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V))

theorem scalar_stable (W : Submodule (Family.algebra σ) V) :
    StableSpace σ (W.restrictScalars F) := fun g _ hx => W.smul_mem (Family.op σ g) hx

theorem atom_iff (W : Submodule (Family.algebra σ) V) :
    IsAtom W ↔ Flag.Piece σ ⊥ (W.restrictScalars F) := by
  have zero (Y : Submodule (Family.algebra σ) V) :
      Y.restrictScalars F = ⊥ ↔ Y = ⊥ := by
    rw [← Submodule.restrictScalars_bot F (Family.algebra σ) V]
    exact (Submodule.restrictScalars_injective F _ _).eq_iff
  constructor
  · intro h
    refine ⟨⟨scalar_stable σ W,mt (zero W).mp h.1,disjoint_bot_right⟩,?_⟩
    intro U u le
    obtain ⟨Y,rfl⟩ := Clifford.invariant_algebra (σ := σ) U u.1
    have he : Y ≤ W := le
    exact ((he.eq_or_lt.resolve_right (fun lt => u.2.1 ((zero Y).mpr (h.2 Y lt)))).ge : W ≤ Y)
  · intro e
    refine ⟨mt (zero W).mpr e.1.2.1,?_⟩
    intro Y lt
    by_contra ne
    exact lt.not_ge (e.2 (Y.restrictScalars F)
      ⟨scalar_stable σ Y,mt (zero Y).mp ne,disjoint_bot_right⟩ lt.le)

def Good (A : Subgroup G) (U : Submodule F V) :=
  Flag.Piece σ ⊥ U ∧ ¬ U ≤ stationary (σ.comp A.subtype)

theorem good_iff (A : Subgroup G) (W : Submodule (Family.algebra σ) V) :
    Good σ A (W.restrictScalars F) ↔ IsAtom W ∧ (onPart σ W).comp A.subtype ≠ 1 := by
  rw [Good,← atom_iff,Ne,invisible_iff σ (fun _ : Unit => A.subtype) W ()]

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
