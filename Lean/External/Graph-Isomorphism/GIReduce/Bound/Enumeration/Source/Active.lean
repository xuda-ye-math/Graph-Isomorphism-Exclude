module

public import GIReduce.Bound.Enumeration.Source.Selected
public import GIReduce.Bound.Ordinary.Elementary.MixedWide
public import GIReduce.Bound.Ordinary.Elementary.SlotWeight

@[expose] public section

/-!
# Cost of all active perfect chief factors

Detect the independent inner coordinates on two source orbits.
The greedy selection estimate then pays for all active coordinates.
This applies to any faithful permutation source of the action and in
particular to the original elementary cover of a child.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Source GI.Simple GI.Selection
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)
    {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

include S hπ

theorem active_index (main : GI.CFSG.Factors) :
    ∏ i : C.activeSlots, minIndex (C.activeSeries.slotType i) ≤
      Nat.card X ^ (4*GI.CFSG.Scale.outerPower*(257+GI.CFSG.Scale.outerPower)) := by
  obtain ⟨D⟩ := C.selected_detector
  have h := (S.subgroup C.selectedPreimage).detect_index π hπ C.selectedRead_onto D
    GI.CFSG.Scale.outerPower_pos (.of_order main.outer_order)
  rw [pow_mul]
  exact (C.active_slot_product main.outer_order).trans (Nat.pow_le_pow_left h _)

theorem active_weight (main : GI.CFSG.Factors) :
    2 ^ omegaSum (fun i : C.activeSlots => Source.width (C.activeSeries.slotType i)) ≤
      Nat.card X ^ wideSlotExponent :=
  weight_power (fun i : C.activeSlots => C.activeSeries.slotType i) (fun _ => le_rfl)
    (C.active_index S π hπ main)

end GI.Vector.Affine.Frame.Chief

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Vector.Source GI.Selection
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    (x : Call F hd k) (t : Top x) (C : t.frame.Restriction) (D : C.child.Chief)

include x t C in
theorem active_weight (main : GI.CFSG.Factors) :
    2 ^ omegaSum (fun i : D.activeSlots => width (D.activeSeries.slotType i)) ≤
      j.measure ^ wideSlotExponent := by
  have h := D.active_weight (child_origin x t C) j.base.domain.ρ.toPerm
    j.base.domain.faithful main
  rw [Nat.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left j.degree_le_measure _)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
