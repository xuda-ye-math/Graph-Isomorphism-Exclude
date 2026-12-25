module

public import GIReduce.LogSquared.Positions.TreeDualSlotData

@[expose] public section

/-!
# A passive matrix factor retains its ambient group through subsequent restrictions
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

structure PassiveFactor (p r : ℕ) where
  G : Type
  [group : Group G]
  [finite : Finite G]
  F : Type
  [field : Field F]
  [scalars : Finite F]
  [characteristic : CharP F p]
  V : Type
  [add : AddCommGroup V]
  [modF : Module F V]
  [vectors : Finite V]
  ρ : G →* (V ≃ₗ[F] V)
  faithful : Injective ρ
  small : Small (sectionBits r) G
  fits : inheritedWidth F V ≤ r
  order : Nat.clog 2 (Nat.card G) ≤ smallRate * (eighth r)^7 * inheritedWidth F V

attribute [instance] PassiveFactor.group PassiveFactor.finite PassiveFactor.field
  PassiveFactor.scalars PassiveFactor.characteristic PassiveFactor.add PassiveFactor.modF
  PassiveFactor.vectors

variable {p r : ℕ} (B : PassiveFactor p r)

def passiveWidth := inheritedWidth B.F B.V

theorem empty_factor (h : passiveWidth B = 0) : Subsingleton B.G := by
  have hb : Nat.clog 2 (Nat.card B.G) ≤ 0 := by
    simpa [← show passiveWidth B = inheritedWidth B.F B.V from rfl,h] using B.order
  have hs := (Nat.le_pow_clog (by decide : 1 < 2) (Nat.card B.G)).trans
    (Nat.pow_le_pow_right (by decide) hb)
  by_contra hn
  have := not_subsingleton_iff_nontrivial.mp hn
  exact (Finite.one_lt_card (α := B.G)).not_ge hs

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

