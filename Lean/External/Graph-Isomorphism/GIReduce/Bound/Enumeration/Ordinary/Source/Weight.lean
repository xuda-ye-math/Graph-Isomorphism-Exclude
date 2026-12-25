module

public import GIReduce.Bound.Enumeration.Ordinary.Source.Entries
public import GIReduce.Bound.Enumeration.Source.Active

@[expose] public section

/-!
# Active weights on reached relative modules

A simple module along the affine descent still has a permutation
source on at most the original number of letters. The active weight
is therefore bounded using that initial size throughout the descent.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Source GI.Selection
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem sourced_weight (source : Sourced N.action n) (main : GI.CFSG.Factors) :
    2 ^ omegaSum (fun i : C.activeSlots => Source.width (C.activeSeries.slotType i)) ≤
      n ^ wideSlotExponent := by
  have := N.dimension_pos_iff.mp C.positive
  obtain ⟨S⟩ := source.simple C.simple
  have h := C.active_weight S.origin S.perm S.faithful main
  rw [Nat.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left S.small _)

end GI.Vector.Affine.Frame.Chief
