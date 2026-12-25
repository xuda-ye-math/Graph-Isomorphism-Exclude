module

public import GIReduce.LogSquared.Positions.TreeDualLifts

@[expose] public section

/-!
# Minimum dimension of each moving atom over the inherited field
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

open Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

theorem basis_count :
    Nat.card σ.range ≤ Nat.card V ^ finrank F V := by
  classical
  let _ : Module.Finite F V := Module.Finite.of_finite
  let b := finBasis F V
  let e (g : σ.range) (i : Fin (finrank F V)) := g.val (b i)
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (LinearEquiv.toLinearMap_injective (b.ext (congrFun h)))
  have hs := Nat.card_le_card_of_injective e hi
  rw [Nat.card_fun,Nat.card_fin] at hs
  exact hs

theorem inherited_dimension {I : Type} {A : I → Type} [∀ i, Group (A i)]
    (τ : ∀ i, A i →* G) {r : ℕ} (hg : (⨆ i, (τ i).range) = ⊤)
    (hl : ∀ i, Family.Floor (A i) (2^(sectionBits r)+1))
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0) (hw : Nat.card V ≤ 2^r)
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    r^3 ≤ finrank F (W.restrictScalars F)^4 := by
  have ht := atom_large τ σ hg hl hf W ha
  have hs := (Nat.card_le_card_of_injective (W.restrictScalars F).subtype
    (W.restrictScalars F).subtype_injective).trans hw
  have hb := ht.trans_le ((basis_count (onPart σ W)).trans (Nat.pow_le_pow_left hs _))
  rw [← pow_mul] at hb
  exact column_power (lt_of_not_ge fun h => hb.not_ge (Nat.pow_le_pow_right (by decide) h))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

