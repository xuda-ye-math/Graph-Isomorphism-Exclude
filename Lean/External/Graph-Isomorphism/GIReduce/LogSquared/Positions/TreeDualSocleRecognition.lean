module

public import GIReduce.LogSquared.Positions.TreeDualSocleLetters

@[expose] public section

/-!
# Every factor above the order cutoff survives the finite model scan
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

attribute [local instance] alone_finite

variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))

include hi hw hq hr main in
theorem large_recognized (h : highThreshold ≤ r)
    (i : Kept P (discard P (sectionBits r))) :
    i.val ∉ Passive.discarded P tables 512 r := by
  obtain ⟨hu,_,hl,hs⟩ := three_rates (a := normalCost) (b := lettersCost)
    (c := scanCost) h
  intro he
  apply i.property
  by_cases ha : Simple.NaturalAlternating (simpleType P i.val)
  · exact small_letters σ hi hw q hq P hr main hl i.val ha
  have hh : ∀ j, (alone σ).width j ≤ r := fun _ => hw
  have ht := (socle_bounds (alone σ) 0 q hq P main (alone_gap σ hi) hh).2.2.2 i.val
  have hp := discarded_price P main tables 512 i.val he ha
  rw [discarded]
  refine (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact hp.trans (scan_room (d := dropRate 512) hu hs ht)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

