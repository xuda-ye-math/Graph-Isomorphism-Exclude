module

public import GITheory.Group.Height.Outer.Local
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# Remaining families for the outer height estimate

The small-order alternative in the explicit classification and all
alternating degrees are covered by elementary estimates. A proof for
large classical or exceptional groups may use any bound on subgroup
height, including one obtained by an order or a derived-length estimate.
-/

namespace GI.Height.OuterBudget

open Simple

variable {T S : Type} [Group T] [Finite T] [Group S] [Finite S]

theorem Fits.transport {e : ℕ} (h : Fits T e) (f : T ≃* S) : Fits S e := by
  intro U
  let i := (outerCongr f).symm.toMonoidHom.comp U.subtype
  have hi : Function.Injective i := (outerCongr f).symm.injective.comp U.subtype_injective
  exact (h i.range).equiv (MonoidHom.ofInjective hi).symm

theorem Low.transport (h : Low T) (f : T ≃* S) : Low S := by
  obtain ⟨e,he,hf⟩ := h
  exact ⟨e,volume.congr f ▸ he,hf.transport f⟩

/-- The sole outer hypothesis for the height argument. -/
def Estimates : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S], Low S

theorem Estimates.of_solvable (h : OuterSolvable.{0}) : Estimates :=
  fun S _ _ _ _ => Low.of_solvable (h S)

theorem Estimates.of_large
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → Low S) : Estimates := by
  intro S _ _ _ _
  by_cases ha : 5 ≤ letters S
  · exact Low.of_alternating ha
  rcases le_or_gt (Nat.card S) (2^1024) with hs|hs
  · exact Low.of_small hs
  exact h S ha hs

theorem Estimates.of_models (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S →
      (ClassicalFamily S ∨ SuzukiFamily.{0,0} S ∨ SmallRee.{0,0} S ∨ LargeRee.{0,0} S ∨
        SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_large
  intro S _ _ _ _ ha hs
  rcases main S with ⟨m,hm,⟨f⟩⟩|hc|hb|hr
  · exact Low.of_natural ⟨m,hm,⟨f⟩⟩
  · exact h S ha hs (Or.inl hc)
  · exact (hs.not_ge (hb.trans (by omega))).elim
  exact h S ha hs (Or.inr hr)

end GI.Height.OuterBudget
