module

public import GIE.Positions.Index
public import GIE.Positions.Numbers

@[expose] public section

/-! # The projective kernel on each remaining simple slot -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open GI.Simple GI.LogSquared.Alphabet
abbrev degree (a : x.chief.activeSlots) := minIndex (x.chief.movingType a)

theorem two (a : x.chief.activeSlots) : 2 ≤ degree x a := two_le_minIndex

theorem plain (cfsg : GI.CFSG) (i : x.Index) (hn : ¬ x.isAlternating i) {r : ℕ}
    (hr : degree x (x.chief.activeRows.get i) ≤ 2^r) :
    (x.chief.movingAut (x.chief.activeRows.get i)).ker.index ≤
      (degree x (x.chief.activeRows.get i))^(9*r*Elements.cost) := by
  let a := x.chief.activeRows.get i
  have h : ¬GI.LogSquared.Wide.Wire.CoordinatePlay.large (x.chief.movingType a) := by
    rintro ⟨n,j,⟨e⟩⟩
    exact hn ⟨n,by omega,⟨(x.slotIso a).trans e⟩⟩
  rw [Subgroup.index_ker]
  exact (x.chief.movingAut a).range.card_le_card_group.trans
    ((Elements.aut_bound cfsg (embeds_minIndex _) h).trans
      (small_bound (two x a) hr (Binary.pow_clog_le (by omega))))

end GIE.Positions
