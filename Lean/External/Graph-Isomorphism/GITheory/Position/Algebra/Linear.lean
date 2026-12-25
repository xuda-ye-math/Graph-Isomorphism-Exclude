module

public import GITheory.Position.Algebra.Separation

@[expose] public section

/-!
# The linear span formulation of algebraic separation

The coefficient algebra contains the ground scalars, so its right cosets
generate the same additive subgroup and linear space. This identifies
the tests before applying finite-ring separation.
-/

namespace GI.Position

namespace UnitSection

variable {S R : Type*} [Group S] [Ring R] (D : UnitSection S R)
  {F : Type*} [CommRing F] [Algebra F R]

def algebra (ha : ∀ c : F, algebraMap F R c ∈ D.B) (L : Subgroup S) : Subalgebra F R where
  toSubsemiring := (D.ring L).toSubsemiring
  algebraMap_mem' c := D.coeff_mem L ⟨_,ha c⟩

theorem span_linear (ha : ∀ c : F, algebraMap F R c ∈ D.B) (L : Subgroup S) :
    (D.algebra ha L).toSubmodule = Submodule.span F (D.terms L) := by
  apply le_antisymm
  · intro x hx
    change x ∈ D.span L at hx
    exact (AddSubgroup.closure_le (Submodule.span F (D.terms L)).toAddSubgroup).mpr
      Submodule.subset_span hx
  · exact Submodule.span_le.mpr fun _ hx => AddSubgroup.subset_closure hx

end UnitSection

open WreathAction

universe u v

theorem algebraic_separation {F R : Type*} {S : Type u} [Field F] [Group S] [Finite S]
    [Ring R] [Finite R] [Algebra F R] {A X : Type v} [Group A] [Fintype X] [DecidableEq X]
    (base : DoubleTest.{u,v}) (f : S →* Wreath A X) (hf : Function.Injective f)
    (K : Subgroup S) [Group.IsPerfect K] (I : Finset X) (hk : (slots f).support K ⊆ I)
    (B : Subalgebra F R) (s : S → Rˣ) (ho : s 1 = 1)
    (hn : ∀ g : S, ∀ b ∈ B, (↑(s g)⁻¹ : R) * b * ↑(s g) ∈ B)
    (hd : ∀ g h : S, ∃ u : Bˣ, (s g : R) * ↑(s h) = (s (g*h) : R) * ((u : B) : R))
    (test : ∀ J : Finset X, Disjoint I J → J.card ≤ 1 + Nat.log 2 (Nat.card X) →
      ∀ k ∈ K, (s k : R) ∈ Submodule.span F {x | ∃ g ∈ (slots f).lock (I ∪ J),
        ∃ b ∈ B, x = (s g : R) * b}) :
    ∀ k ∈ K, ∃ u : Bˣ, (s k : R) = ((u : B) : R) := by
  let D : UnitSection S R :=
    ⟨B.toSubring,s,ho,fun g b => hn g b b.property,hd⟩
  refine D.separate base f hf K I hk ?_
  intro J hj hb k h
  let L := (slots f).lock (I ∪ J)
  have he : D.terms L = {x | ∃ g ∈ L, ∃ b ∈ B, x = (s g : R) * b} := by
    ext x
    constructor
    · rintro ⟨g,hg,a,ha⟩
      exact ⟨g,hg,a,a.property,ha⟩
    · rintro ⟨g,hg,a,ha,he⟩
      exact ⟨g,hg,⟨a,ha⟩,he⟩
  change (s k : R) ∈ (D.algebra (F := F) B.algebraMap_mem L).toSubmodule
  rw [D.span_linear,he]
  exact test J hj hb k h

end GI.Position
