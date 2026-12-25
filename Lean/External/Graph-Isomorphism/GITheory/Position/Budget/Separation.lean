module

public import GITheory.Position.Algebra.Family
public import GITheory.Position.Algebra.Linear
public import GITheory.Position.Budget.Orbits

@[expose] public section

/-!
# Algebraic separation without a classification hypothesis
-/

namespace GI.Position.BudgetTest

open WreathAction

universe u v w

section

variable {S : Type u} [Group S] [Finite S] {A X : Type v} [Group A] [Fintype X]
  (f : S →* Wreath A X)

def family (I : Finset X) : Set (Subgroup S) :=
  {L | ∃ U J : Finset X, U.card ≤ 1 ∧ J.card ≤ Splitting.budget (Nat.card X) ∧
    test f I U J = L}

theorem detects (hf : Function.Injective f) (K : Subgroup S) [Group.IsPerfect K]
    (I : Finset X) (hk : (slots f).support K ⊆ I) : Detects.{w} K (family f I) := by
  intro Z ρ z hit
  exact orbits f hf K I hk ρ z (fun U J hu hj => hit _ ⟨U,J,hu,hj,rfl⟩)

theorem separate {R : Type w} [Ring R] [Finite R] (D : UnitSection S R)
    (f : S →* Wreath A X) (hf : Function.Injective f)
    (K : Subgroup S) [Group.IsPerfect K] (I : Finset X) (hk : (slots f).support K ⊆ I)
    (h : ∀ U J : Finset X, U.card ≤ 1 → J.card ≤ Splitting.budget (Nat.card X) →
      ∀ k ∈ K, (D.s k : R) ∈ D.span (test f I U J)) :
    ∀ k ∈ K, ∃ u : D.Bˣ, (D.s k : R) = ((u : D.B) : R) := by
  have hl : (slots f).lock I ∈ family f I := ⟨∅,∅,by simp,by simp,test_empty f I⟩
  apply D.separate_family (detects f hf K I hk) hl (fun _ a _ b => commute f hf hk a b)
  rintro _ ⟨U,J,hu,hj,rfl⟩
  exact h U J hu hj

end

theorem algebraic_separation {F R : Type*} {S : Type u} [Field F] [Group S] [Finite S]
    [Ring R] [Finite R] [Algebra F R] {A X : Type v} [Group A] [Fintype X]
    (f : S →* Wreath A X) (hf : Function.Injective f)
    (K : Subgroup S) [Group.IsPerfect K] (I : Finset X) (hk : (slots f).support K ⊆ I)
    (B : Subalgebra F R) (s : S → Rˣ) (ho : s 1 = 1)
    (hn : ∀ g : S, ∀ b ∈ B, (↑(s g)⁻¹ : R) * b * ↑(s g) ∈ B)
    (hd : ∀ g h : S, ∃ u : Bˣ, (s g : R) * ↑(s h) = (s (g*h) : R) * ((u : B) : R))
    (h : ∀ U J : Finset X, U.card ≤ 1 → J.card ≤ Splitting.budget (Nat.card X) →
      ∀ k ∈ K, (s k : R) ∈ Submodule.span F {x | ∃ g ∈ test f I U J,
        ∃ b ∈ B, x = (s g : R) * b}) :
    ∀ k ∈ K, ∃ u : Bˣ, (s k : R) = ((u : B) : R) := by
  let D : UnitSection S R :=
    ⟨B.toSubring,s,ho,fun g b => hn g b b.property,hd⟩
  refine separate D f hf K I hk ?_
  intro U J hu hj k hkey
  let L := test f I U J
  have he : D.terms L = {x | ∃ g ∈ L, ∃ b ∈ B, x = (s g : R) * b} := by
    ext x
    constructor
    · rintro ⟨g,hg,a,ha⟩
      exact ⟨g,hg,a,a.property,ha⟩
    · rintro ⟨g,hg,a,ha,he⟩
      exact ⟨g,hg,⟨a,ha⟩,he⟩
  change (s k : R) ∈ (D.algebra (F := F) B.algebraMap_mem L).toSubmodule
  rw [D.span_linear,he]
  exact h U J hu hj k hkey

end GI.Position.BudgetTest
