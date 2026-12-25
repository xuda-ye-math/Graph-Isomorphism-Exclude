module

public import GITheory.Group.Height.Outer.Orthogonal.Cover.Family
public import GITheory.Group.Height.Outer.Orthogonal.Quotient.Derived
public import GITheory.Group.Height.Outer.PSU.Solvable

@[expose] public section

/-!
# The outer budget for the projective orthogonal family

Large perfect simple projective orthogonal groups have outer derived
length at most four. The remaining bounded-order branch is covered
directly by the local cardinal estimate. Thus all four classical
families satisfy the required budget, leaving only exceptional types
in the reduction from the explicit classification.
-/

namespace GI.Simple

universe v

variable {T : Type*} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem ProjectiveOrthogonal.outer_derived_of_large (h : ProjectiveOrthogonal.{_,v} T)
    (hs : 2^1024 < Nat.card T) : Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  rcases h.regular_cases with he|hw|⟨F,Z,_,_,_,_,_,R,q,hr,hsize,hq,hk⟩
  · exact (not_le.mpr hs he).elim
  · exact le_bot_iff.mp ((Subgroup.derivedSeries_antitone _ (by decide : 2 ≤ 4)).trans hw.outer_derived.le)
  exact Height.OuterBudget.Quad.outer_derived hr q hq hk.le hsize

theorem ProjectiveOrthogonal.outer_solvable_of_large (h : ProjectiveOrthogonal.{_,v} T)
    (hs : 2^1024 < Nat.card T) : Group.IsSolvable (Outer T) :=
  (Group.isSolvable_def _).mpr ⟨4,h.outer_derived_of_large hs⟩

end GI.Simple

namespace GI.Height.OuterBudget

open GI.Simple

universe v

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem Fits.of_orthogonal_large (h : ProjectiveOrthogonal.{0,v} T) (hs : 2^1024 < Nat.card T) :
    Fits T 4 := Fits.of_derived (h.outer_derived_of_large hs)

theorem Low.of_orthogonal (h : ProjectiveOrthogonal.{0,v} T) : Low T := by
  rcases le_or_gt (Nat.card T) (2^1024) with hs|hs
  · exact Low.of_small hs
  exact ⟨4,(show 4^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_orthogonal_large h hs⟩

theorem Estimates.of_non_classical (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      ¬ ProjectiveSymplectic.{0,0} S → ¬ ProjectiveUnitary.{0,0} S →
      ¬ ProjectiveOrthogonal.{0,0} S → (SuzukiFamily.{0,0} S ∨ SmallRee.{0,0} S ∨
        LargeRee.{0,0} S ∨ SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_non_unitary main
  intro S _ _ _ _ ha hs hp hw hu hm
  by_cases ho : ProjectiveOrthogonal.{0,0} S
  · exact Low.of_orthogonal ho
  exact h S ha hs hp hw hu ho (hm.resolve_left ho)

end GI.Height.OuterBudget
