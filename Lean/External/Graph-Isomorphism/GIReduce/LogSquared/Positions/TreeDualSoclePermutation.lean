module

public import GIReduce.LogSquared.Positions.TreeDualSocleRates

@[expose] public section

/-!
# The quotient by the full socle preimage is small in one position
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
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] (hi : Injective σ)

variable [Finite F] [Finite G] {r : ℕ} (hw : inheritedWidth F V ≤ r)
    {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] [Finite Q] [Group.IsSolvable q.ker]
    (hr : RadicalFree Q) (main : CFSG)

open GI.Abelian.Heavy GI.LogSquared.Models

attribute [local instance] idle_solvable

omit [Finite G] in
theorem alone_finite (i : Unit) : Finite ((alone σ).E i) := inferInstanceAs (Finite F)

attribute [local instance] alone_finite

include hw in
omit [Finite G] [Finite V] in
theorem dim_le_width : finrank F V ≤ r :=
  (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) (Finite.one_lt_card (α := F)))).trans hw

include hi hw hq hr main in
theorem small_permutation (h : fitsHigh r normalCost) :
    (layer q P).index ≤ 2^(sectionBits r) := by
  have hg := alone_gap σ hi
  have hh : ∀ i, (alone σ).width i ≤ r := fun _ => hw
  obtain ⟨hk,_,hs,_⟩ := socle_bounds (alone σ) 0 q hq P main hg hh
  have hn := power_degree (alone σ) 0 q hq P hg hh hr
  refine (socle_index q hq P hr hn main).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply normal_room (x := Named.countRate) (d := LayerCharge.rate) h
  · rw [show 4*0+1 = 1 by decide,one_mul] at hk
    apply hk.trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rw [Named.dimensions,Fintype.sum_unique]
    exact dim_le_width (V := V) (F := F) hw
  · refine hs.trans (Nat.mul_le_mul_left _ ?_)
    simpa using hh ()

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

