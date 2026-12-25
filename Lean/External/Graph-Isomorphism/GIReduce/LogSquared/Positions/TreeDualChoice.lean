module

public import GIReduce.LogSquared.Positions.TreeDualRank

@[expose] public section

/-!
# One independent inherited summand for every visible large component
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {I : Type} {A : I → Type} [∀ i, Group (A i)] (τ : ∀ i, A i →* G)

open Module

structure Chosen (r : ℕ) where
  W : I → Submodule (Family.algebra σ) V
  atom : ∀ i, IsAtom (W i)
  detects : ∀ i, (onPart σ (W i)).comp (τ i) ≠ 1
  alone : ∀ i j, i ≠ j → (onPart σ (W i)).comp (τ j) = 1
  large : ∀ i, r^3 ≤ finrank F ((W i).restrictScalars F)^4

variable {r : ℕ}

theorem Chosen.independent (w : Chosen σ τ r) : iSupIndep w.W :=
  chosen_independent σ τ w.W w.atom w.detects w.alone

theorem choose_exists [Finite V] [Fintype I] [IsSemisimpleModule (Family.algebra σ) V]
    (hg : (⨆ i, (τ i).range) = ⊤)
    (hl : ∀ i, Family.Floor (A i) (2^(sectionBits r)+1))
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0) (hw : Nat.card V ≤ 2^r)
    (hc : ∀ i j, i ≠ j → ∀ a b, Commute (τ i a) (τ j b))
    (hv : ∀ i, σ.comp (τ i) ≠ 1) : Nonempty (Chosen σ τ r) := by
  choose W ha hd using fun i => detected_atom σ τ i (hv i)
  refine ⟨⟨W,ha,hd,?_,fun i => inherited_dimension σ τ hg hl hf hw _ (ha i)⟩⟩
  intro i j hn
  by_contra he
  exact hn ((unique_factor τ σ hg hl hf hw hc _ (ha i)).unique (hd i) he)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

