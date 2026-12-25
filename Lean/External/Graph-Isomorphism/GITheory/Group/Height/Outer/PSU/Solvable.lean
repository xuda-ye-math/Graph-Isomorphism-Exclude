module

public import GITheory.Group.Height.Outer.PSU.Quotient.Derived
public import GITheory.Group.Height.Outer.PSU.Normalize.Translations
public import GITheory.Group.Height.Outer.PSU.Cover.Family
public import GITheory.Group.Height.Outer.PSp.Solvable

@[expose] public section

/-!
# The outer derived length of finite projective special unitary groups

A nontrivial involution defines the Hermitian case. Dimension two is
projective linear over the fixed field. In every larger dimension the
translation group is intrinsic, and the ordered root-pair calculation
gives the four-step bound, including over the smallest fixed field.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Simple

theorem outer_derived {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Finite F]
    [Nonempty ι] [Group T] [IsSimpleGroup T] [Group.IsPerfect T] {u : F} (hu : star u ≠ u)
    (q : SU ι F →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (SU ι F)) :
    Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  obtain ⟨δ,hd,hs⟩ := Hermitian.skew hu
  apply derived_of_translations q hq hk hu hd hs
  intro a
  exact translations_preserved q hq hk hu a.val ((mem_pair q δ hd hs _).mp a.property).1

end GI.Height.OuterBudget.Unitary

namespace GI.Simple

universe v

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem ProjectiveUnitary.outer_derived (h : ProjectiveUnitary.{_,v} T) :
    Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  rcases h.linear_or_cover with hl|⟨n,F,_,_,_,q,⟨u,hu⟩,hq,hk⟩
  · exact le_bot_iff.mp ((Subgroup.derivedSeries_antitone _ (by decide : 2 ≤ 4)).trans hl.outer_derived.le)
  exact Height.OuterBudget.Unitary.outer_derived hu q hq hk.le

theorem ProjectiveUnitary.outer_solvable (h : ProjectiveUnitary.{_,v} T) :
    Group.IsSolvable (Outer T) := (Group.isSolvable_def _).mpr ⟨4,h.outer_derived⟩

end GI.Simple

namespace GI.Height.OuterBudget

open GI.Simple

universe v

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem Fits.of_unitary (h : ProjectiveUnitary.{0,v} T) : Fits T 4 :=
  Fits.of_derived h.outer_derived

theorem Low.of_unitary (h : ProjectiveUnitary.{0,v} T) : Low T :=
  ⟨4,(show 4^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_unitary h⟩

theorem Estimates.of_non_unitary (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      ¬ ProjectiveSymplectic.{0,0} S → ¬ ProjectiveUnitary.{0,0} S →
      (ProjectiveOrthogonal.{0,0} S ∨ SuzukiFamily.{0,0} S ∨ SmallRee.{0,0} S ∨
        LargeRee.{0,0} S ∨ SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_non_symplectic main
  intro S _ _ _ _ ha hs hp hw hm
  by_cases hu : ProjectiveUnitary.{0,0} S
  · exact Low.of_unitary hu
  exact h S ha hs hp hw hu (hm.resolve_left hu)

end GI.Height.OuterBudget
