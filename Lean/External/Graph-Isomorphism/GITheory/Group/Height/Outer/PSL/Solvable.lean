module

public import GITheory.Group.Height.Outer.PSL.Derived
public import GITheory.Group.Height.Outer.PSL2.Abelian
public import GITheory.Group.Height.Outer.Catalog

@[expose] public section

/-!
# The projective linear family needs no outer hypothesis

The commutator subgroup of the outer group is abelian in every dimension.
The field and the group being identified can lie in different universes.
The application to heights uses the same universe as the height functions.
-/

namespace GI.Simple

open scoped MatrixGroups

universe v

variable {T : Type*} [Group T]

theorem ProjectiveLinear.outer_derived (h : ProjectiveLinear.{_,v} T) :
    Subgroup.derivedSeries (Outer T) 2 = ⊥ := by
  obtain ⟨n,F,_,_,⟨e⟩⟩ := h
  rw [← Subgroup.map_derivedSeries_eq (f := (outerCongr e).toMonoidHom) (outerCongr e).surjective]
  cases n with
  | zero => rw [Height.OuterBudget.RankTwo.outer_derived_two,Subgroup.map_bot]
  | succ n =>
    have hd : Subgroup.derivedSeries (Outer PSL(n+1+2,F)) 2 = ⊥ :=
      Height.OuterBudget.Projective.outer_derived n F
    rw [hd,Subgroup.map_bot]

theorem ProjectiveLinear.outer_solvable (h : ProjectiveLinear.{_,v} T) :
    Group.IsSolvable (Outer T) := (Group.isSolvable_def _).mpr ⟨2,h.outer_derived⟩

end GI.Simple

namespace GI.Height.OuterBudget

open GI.Simple

universe v

theorem Fits.of_projective {T : Type} [Group T] [Finite T] (h : ProjectiveLinear.{0,v} T) :
    Fits T 2 :=
  Fits.of_derived h.outer_derived

theorem Low.of_projective {T : Type} [Group T] [Finite T] (h : ProjectiveLinear.{0,v} T) :
    Low T :=
  ⟨2,(show 2^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_projective h⟩

theorem Estimates.of_non_projective (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      (ProjectiveSymplectic.{0,0} S ∨ ProjectiveUnitary.{0,0} S ∨ ProjectiveOrthogonal.{0,0} S ∨
        SuzukiFamily.{0,0} S ∨ SmallRee.{0,0} S ∨ LargeRee.{0,0} S ∨
        SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_models main
  intro S _ _ _ _ ha hs hm
  by_cases hp : ProjectiveLinear.{0,0} S
  · exact Low.of_projective hp
  apply h S ha hs hp
  rcases hm with (hl|hsp|hu|ho)|he
  · exact (hp hl).elim
  · exact Or.inl hsp
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl ho))
  exact Or.inr (Or.inr (Or.inr he))

end GI.Height.OuterBudget
