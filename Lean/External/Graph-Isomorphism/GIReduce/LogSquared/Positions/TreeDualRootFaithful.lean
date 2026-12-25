module

public import GIReduce.LogSquared.Positions.TreeDualPanelIterate

@[expose] public section

/-!
# Initialize the two representations with a single faithful matrix action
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
open Function Module
variable {p r : ℕ} {F V G : Type} [Field F] [AddCommGroup V] [Module F V]
    [Group G] [Finite F] [Module.Finite F V] (σ : G →* (V ≃ₗ[F] V)) (hf : Injective σ)

include hf in
theorem faithful_charge :
    Nat.clog 2 (Nat.card G) ≤ finrank F V * inheritedWidth F V := by
  let b := Module.finBasis F V
  let f := fun (g : G) i => σ g (b i)
  have hi : Injective f := by
    intro x y he
    apply hf
    apply LinearEquiv.toLinearMap_injective
    exact b.ext fun i => congrFun he i
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  have ho := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := V),Module.card_eq_pow_finrank (K := F)] at ho
  apply Nat.clog_le_of_le_pow
  unfold inheritedWidth
  rw [Nat.mul_comm (finrank F V) (_ * _),pow_mul,Nat.mul_comm (finrank F V),pow_mul,
    Nat.card_eq_fintype_card (α := F)]
  exact ho.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card F)) _) _)

variable [CharP F p] (hw : inheritedWidth F V ≤ r)
def faithfulSlot : InheritedAction G p r where
  F := F
  V := V
  vectors := by
    let _ := Fintype.ofFinite F
    exact Finite.of_injective _ (Module.finBasis F V).equivFun.injective
  matrix := σ
  central := by rw [(MonoidHom.ker_eq_bot_iff _).mpr hf]; exact bot_le
  width := hw
  charge := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr hf]
    simp

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

