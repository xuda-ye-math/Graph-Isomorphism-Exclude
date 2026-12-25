module

public import GITheory.Group.Height.Outer.Suzuki.Abelian
public import GITheory.Group.Height.Outer.Orthogonal.Solvable

@[expose] public section

/-!
# The outer budget for the Suzuki family

A single abelian layer suffices. The reduction from the explicit
classification now leaves only the Ree and exceptional families.
-/

namespace GI.Height.OuterBudget

open GI.Simple
universe v
variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T]

theorem Fits.of_suzuki (h : SuzukiFamily.{0,v} T) : Fits T 1 :=
  Fits.of_derived h.outer_derived

theorem Low.of_suzuki (h : SuzukiFamily.{0,v} T) : Low T :=
  ⟨1,(show 1^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_suzuki h⟩

theorem Estimates.of_non_suzuki (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      ¬ ProjectiveSymplectic.{0,0} S → ¬ ProjectiveUnitary.{0,0} S →
      ¬ ProjectiveOrthogonal.{0,0} S → ¬ SuzukiFamily.{0,0} S → (SmallRee.{0,0} S ∨
        LargeRee.{0,0} S ∨ SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_non_classical main
  intro S _ _ _ _ ha hs hp hw hu ho hm
  by_cases hz : SuzukiFamily.{0,0} S
  · exact Low.of_suzuki hz
  exact h S ha hs hp hw hu ho hz (hm.resolve_left hz)

end GI.Height.OuterBudget
