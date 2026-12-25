module

public import GIReduce.LogSquared.Positions.TreePassiveRoundDerivedAxis

@[expose] public section

/-!
# Quotient by the joint commutator of the perfect lifts with the radical
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source
variable {B I : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    (π : B →* ∀ i, T i) (hp : Surjective π) (m : ℕ) (i : I)

def axisDefect := ⁅terminalAxis π m i, π.ker⁆

theorem axisDefect_normal : (axisDefect π m i).Normal := by
  let _ := terminal_normal π m i
  exact commutator_normal _ _

def jointDefect : Subgroup B := ⨆ j, axisDefect π m j

theorem jointDefect_normal : (jointDefect π m).Normal := by
  let _ := axisDefect_normal π m
  exact iSup_normal _

theorem jointDefect_le : jointDefect π m ≤ π.ker :=
  iSup_le (fun _ => commutator_le_right _ _)

theorem jointDefect_primary {p : ℕ} (h : ∀ j, IsPGroup p (axisDefect π m j)) :
    IsPGroup p (jointDefect π m) := by
  let _ := axisDefect_normal π m
  exact Sylow.iSup_of_normal _ h

attribute [local instance] jointDefect_normal

abbrev residual := B ⧸ jointDefect π m

abbrev reduceAxes : B →* residual π m := QuotientGroup.mk' (jointDefect π m)

def residualRead : residual π m →* ∀ j, T j :=
  QuotientGroup.lift _ π (jointDefect_le π m)

theorem residual_apply (x : B) : residualRead π m (reduceAxes π m x) = π x := rfl

def passiveRadical : π.ker →* residual π m := (reduceAxes π m).comp π.ker.subtype

theorem passiveRadical_image : (passiveRadical π m).range = (residualRead π m).ker := by
  ext x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (jointDefect π m) x
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy]
    exact y.property
  · intro hg
    exact ⟨⟨g,hg⟩,rfl⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

