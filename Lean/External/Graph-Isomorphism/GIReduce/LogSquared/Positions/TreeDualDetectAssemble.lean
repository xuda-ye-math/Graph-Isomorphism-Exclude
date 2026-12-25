module

public import GIReduce.LogSquared.Positions.TreeDualDetectPick

@[expose] public section

/-! # Putting the first detecting atoms together without changing rank budgets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Linear Module
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (σ : G →* (V ≃ₗ[F] V))

variable {I : Type} (A : I → Subgroup G) (t : Flag.Index F V) {r : ℕ}

def assembleAtoms (e : ∀ i, ∃ U, Good σ (A i) U)
    (u : ∀ W : Submodule (Family.algebra σ) V, IsAtom W →
      (∃! i, (onPart σ W).comp (A i).subtype ≠ 1) ∧
        r^3 ≤ finrank F (W.restrictScalars F)^4) :
    Chosen σ (fun i => (A i).subtype) r := by
  let U := fun i => pickedAtom σ (A i) t (e i)
  have h (i) : IsAtom (U i) ∧ (onPart σ (U i)).comp (A i).subtype ≠ 1 :=
    picked_spec σ (A i) t (e i)
  refine ⟨U,fun i => (h i).1,fun i => (h i).2,?_,fun i => (u _ (h i).1).2⟩
  intro i j n
  by_contra he
  exact n ((u (U i) (h i).1).1.unique (h i).2 he)

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
