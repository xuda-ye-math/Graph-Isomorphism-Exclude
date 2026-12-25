module

public import GITheory.Group.Height.Outer.Ree.Derived
public import GITheory.Group.Height.Outer.Suzuki.Solvable

@[expose] public section

/-!
# The outer budget for all small Ree models

The exceptional field of order three is covered by the elementary
size estimate. All larger fields give a derived length at most five.
No assumption on the automorphism group is added in either case.
-/

namespace GI.Height.OuterBudget

open GI.Simple

universe v
variable {T : Type} [Group T] [Finite T]

theorem Fits.of_smallRee (h : GI.Simple.SmallRee.{0,v} T) (hn : 3^49 < Nat.card T) :
    Fits T 5 :=
  Fits.of_derived (h.outer_derived hn)

set_option exponentiation.threshold 1024 in
theorem Low.of_smallRee (h : GI.Simple.SmallRee.{0,v} T) : Low T := by
  rcases h.small_or_derived with hs|hd
  · exact Low.of_small ((hs.trans (by decide : 3^49 ≤ 2^80)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 80 ≤ 1024)))
  exact ⟨5,(show 5^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_derived hd⟩

theorem Estimates.of_non_smallRee (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      ¬ ProjectiveSymplectic.{0,0} S → ¬ ProjectiveUnitary.{0,0} S →
      ¬ ProjectiveOrthogonal.{0,0} S → ¬ SuzukiFamily.{0,0} S → ¬ GI.Simple.SmallRee.{0,0} S →
      (LargeRee.{0,0} S ∨ SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_non_suzuki main
  intro S _ _ _ _ ha hs hp hw hu ho hz hm
  by_cases hr : GI.Simple.SmallRee.{0,0} S
  · exact Low.of_smallRee hr
  exact h S ha hs hp hw hu ho hz hr (hm.resolve_left hr)

end GI.Height.OuterBudget
