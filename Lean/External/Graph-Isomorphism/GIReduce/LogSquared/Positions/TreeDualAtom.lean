module

public import GIReduce.LogSquared.Positions.TreeDualColumns
public import GIReduce.LogSquared.Positions.TreeDualThreshold

@[expose] public section

/-!
# The commuting division ring controls the image on a single atom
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
theorem act_count {R X A : Type} [Ring R] [AddCommGroup X] [Module R X] [IsSimpleModule R X]
    [Finite X] (f : A → End (End R X) X) (hi : Function.Injective f) :
    Nat.card A ≤ Nat.card X ^ finrank (End R X) X := by
  classical
  let _ : Module.Finite (End R X) X := Module.Finite.of_finite
  let b := finBasis (End R X) X
  let ev (a : A) (i : Fin (finrank (End R X) X)) := f a (b i)
  have hc := Nat.card_le_card_of_injective ev (fun _ _ h => hi (b.ext (congrFun h)))
  rw [Nat.card_fun,Nat.card_fin] at hc
  exact hc

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    [Group G] (σ : G →* (V ≃ₗ[F] V)) (W : Submodule (Family.algebra σ) V) {r : ℕ}

theorem image_columns [IsSimpleModule (Family.algebra σ) W] :
    Nat.card (onPart σ W).range ≤ Nat.card W ^ finrank (End (Family.algebra σ) W) W := by
  classical
  have act_eq (g : G) (x : W) :
      (onPart σ W g x : W) = Balance.act (Family.algebra σ) W (Family.op σ g) x :=
    Subtype.ext ((closed σ W).restrict_apply (Finset.mem_univ ()) g x)
  let f := onPart σ W
  let pick (x : f.range) := Classical.choose x.property
  have pick_spec (x : f.range) : f (pick x) = x.val := Classical.choose_spec x.property
  refine act_count (R := ↥(Family.algebra σ)) (X := ↥W) (A := ↥f.range)
    (fun x => Balance.act (Family.algebra σ) W (Family.op σ (pick x))) ?_
  intro x y he
  apply Subtype.ext
  rw [← pick_spec,← pick_spec]
  exact LinearEquiv.ext fun v => (act_eq _ v).trans
    ((DFunLike.congr_fun he v).trans (act_eq _ v).symm)

theorem large_columns [IsSimpleModule (Family.algebra σ) W]
    (hw : Nat.card V ≤ 2^r) (hi : 2^(sectionBits r) < Nat.card (onPart σ W).range) :
    sectionBits r < r * finrank (End (Family.algebra σ) W) W := by
  have hl := hi.trans_le ((image_columns σ W).trans
    (Nat.pow_le_pow_left ((Nat.card_le_card_of_injective W.subtype W.subtype_injective).trans hw) _))
  rw [← pow_mul] at hl
  exact lt_of_not_ge fun h => hl.not_ge (Nat.pow_le_pow_right (by decide) h)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

