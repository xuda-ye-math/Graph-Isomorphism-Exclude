module

public import GITheory.Position.Algebra.Labels

@[expose] public section

/-!
# From position tests to pointwise fixation of central idempotents

The argument only uses the ring structure and additive generation.
Neither a splitting field nor a faithful simple module is required.
-/

namespace GI.Position.LiftCover

open FiniteAlgebra WreathAction

universe u v

variable {E R : Type*} [Group E] [Ring R] {S : Type u} [Group S]
  (M : LiftCover E S R) {A X : Type v} [Group A] [Fintype X] [DecidableEq X]
  (f : S →* Wreath A X) (I : Finset X) (K : Subgroup S)

def Passes : Prop :=
  ∀ J : Finset X, Disjoint I J → J.card ≤ 1 + Nat.log 2 (Nat.card X) →
    ∀ g : E, M.q g ∈ K → M.act g ∈ M.span ((slots f).lock (I ∪ J))

theorem base_test (h : M.Passes f I K) (g : E) (hg : M.q g ∈ K) :
    M.act g ∈ M.span ((slots f).lock I) := by
  simpa only [Finset.union_empty] using h ∅ (by simp) (by simp) g hg

theorem fixes [Finite S] [Finite R] [Group.IsPerfect K]
    (base : DoubleTest.{u,v}) (hf : Function.Injective f)
    (hk : (slots f).support K ⊆ I) (h : M.Passes f I K) :
    ∀ g : E, M.q g ∈ K → FixesLabels (M.auto g) := by
  obtain ⟨ρ,hρ⟩ := M.action
  have fix (b : Label M.B) : K ≤ ρ.stabilizer b := by
    refine orbits base f hf K I hk ρ b ?_
    intro J hd hj k hk'
    obtain ⟨g,rfl⟩ := M.onto k
    exact M.label_orbit ρ hρ b (h J hd hj g hk')
  intro g hg
  apply (fixesLabels_iff _).mpr
  intro b
  have h1 : ρ.act b (M.q g⁻¹) = b := fix b (by rw [map_inv]; exact K.inv_mem hg)
  have he := hρ b g⁻¹
  rw [inv_inv, h1] at he
  exact he.symm

end GI.Position.LiftCover
