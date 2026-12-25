module

public import GITheory.LogSquared.Classical.Absolute
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section

/-!
# Descending invariant subspaces along a field extension
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {G J K : Type*} [Group G] [Group J] [Field K] [Algebra E K]
    {Q : ProjectiveRight E J V} {μ : G →* J}

theorem Absolute.inner (h : Absolute K Q μ) : InnerIrreducible Q μ := by
  intro U hu
  by_cases hz : U = ⊥
  · exact Or.inl hz
  have hn : U.baseChange K ≠ ⊥ := by
    intro he
    exact hz (Submodule.baseChange_injective (he.trans (Submodule.baseChange_bot K).symm))
  right
  apply Submodule.baseChange_injective (A := K)
  rw [Submodule.baseChange_top]
  apply h _ hn
  intro g
  let B := (Q.act (μ g)).baseChange E K V V
  suffices hs : U.baseChange K ≤ (U.baseChange K).comap B.toLinearMap from fun _ hx => hs hx
  rw [Submodule.baseChange_le_iff_le_comap]
  intro x hx
  change B (1 ⊗ₜ[E] x) ∈ U.baseChange K
  rw [LinearEquiv.baseChange_tmul]
  exact tmul_mem_baseChange_of_mem _ (hu g x hx)

theorem Absolute.pull {H : Type*} [Group H] (h : Absolute K Q μ)
    (π : H →* G) (hπ : Function.Surjective π) : Absolute K Q (μ.comp π) := by
  intro U hn hu
  apply h _ hn
  intro g
  obtain ⟨a,rfl⟩ := hπ g
  exact hu a

end GI.LogSquared.Classical.Twist.Data

