module

public import GIReduce.LogSquared.Positions.TreeDualDetectAssemble

@[expose] public section

/-! # One specified detecting atom for each large coordinate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Vector.Source GI.Linear GI.Abelian.Heavy.Normalizer
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V)) {p r : ℕ} (k : High G p r)
    [Finite V] [IsSemisimpleModule (Family.algebra σ) V] (hi : Injective σ)
variable [Finite G] [Finite F] (hw : inheritedWidth F V ≤ r)
local notation "τ" => σ.comp k.E.subtype
local notation "μ" => active τ

include hi hw in
theorem available (i : k.I) : ∃ U, Good μ (cover k i).L U := by
  obtain ⟨w,_⟩ := (select_atoms σ k.E (cover k) hi k.central k.large hw).2
  exact ⟨_,(good_iff μ (cover k i).L (w.W i)).mpr ⟨w.atom i,w.detects i⟩⟩

def chosen (t : Flag.Index F ↥(moving τ)) : Chosen μ (fun i => (cover k i).L.subtype) r :=
  assembleAtoms μ (fun i => (cover k i).L) t (available σ k hi hw)
    (select_atoms σ k.E (cover k) hi k.central k.large hw).1

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
