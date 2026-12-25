module

public import GIReduce.LogSquared.Coordinates.WholeGate
public import GIReduce.LogSquared.Coordinates.NativeScan

@[expose] public section

/-! # Separate the two tests on an element of the actual label stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

namespace Row
variable {C} (R : Row C) (c : CoverFacts) (main : GI.CFSG)

theorem limit_tests (g : R.group) :
    g ∈ R.limit c main (orbits C) ↔
      g ∈ R.branch ∧ ∀ a, Physical.keptTest C g.val a := by
  rw [limit_mem]
  constructor
  · rintro ⟨hg,h⟩
    exact ⟨hg,(Physical.whole_iff C c main R.projection ⟨g,hg⟩).mp h⟩
  rintro ⟨hg,h⟩
  exact ⟨hg,(Physical.whole_iff C c main R.projection ⟨g,hg⟩).mpr h⟩

end Row

theorem original_limits (c : CoverFacts) (main : GI.CFSG) (a : (joined C c main).I)
    (g : (original C c main a).group) :
    g ∈ (original C c main a).limit c main (orbits C) ↔
      (original C c main a).membership g = true ∧ ∀ j, Physical.keptTest C g.val j :=
  ((original C c main a).limit_tests c main g).trans
    (and_congr_left' ((original C c main a).membership_iff g).symm)

end GI.LogSquared.Coordinates.Native
end
