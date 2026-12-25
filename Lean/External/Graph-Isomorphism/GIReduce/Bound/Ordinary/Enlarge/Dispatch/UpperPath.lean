module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Upper

@[expose] public section

/-!
# Upper quotients as transitions of the ordinary record

A single potential unit is lost across a complete upper edge.
Both an exact recursive size bound and a transition of the
retained slot record follow from the same copy count.
-/

namespace GI.Faithful.Ordinary.Frame.UpperEdge

open GI.Height GI.Tasks GI.Bound

variable {d copies : ℕ} {j u : Internal d} {F : Frame j} {H : Frame u}
    (h : F.UpperEdge H copies)

include h

theorem step (hp : 0 < H.taskMass) : Label.Step H.taskLabel F.taskLabel :=
  ⟨H.potential_nonneg,(show H.taskPotential + 1/2^15 ≤ F.taskPotential from
    (add_le_add le_rfl (by norm_num : (1:ℝ)/2^15 ≤ 1)).trans (h.gap hp))⟩

theorem lower {hd : 5 ≤ d} (hn : ¬ H.Reached hd) : H.taskLabel.rank < F.taskLabel.rank :=
  Label.next_rank (x := F.taskLabel) (by intro he; cases he)
    (.first (h.step (H.unfinished_mass hd hn)))

theorem move (W : ℕ) (hc : copies ≤ 4) : Record.Move W F.localRecord H.localRecord := by
  apply Record.Move.quotient (by intro he; cases he) h.width
  change (H.taskMass : ℝ) ≤ 2^18 * F.taskMass
  exact_mod_cast h.mass.trans (Nat.mul_le_mul_right F.taskMass (hc.trans (by decide : 4 ≤ 2^18)))

theorem reach {tree : TaskTree} {W : ℕ} {x : Record} (hc : copies ≤ 4)
    (hr : Record.Reaches tree W x F.localRecord)
    (hp : 0 < H.taskMass) (hm : tree.HasMass H.taskMass) :
    Record.Reaches tree W x H.localRecord :=
  .next hr (h.step hp) (h.move W hc) hm

theorem measure : u.measure ≤ (copies * j.degree + 2)^5 :=
  (u.compressed_size h.compact).trans (by rw [h.cover])

theorem upper_size (hc : copies ≤ 4) : u.measure ≤ (4*j.degree+2)^5 :=
  h.measure.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 2) _)

theorem polynomial (hc : copies ≤ 4) : u.measure ≤ j.measure^15 := by
  have h4 := (by decide : 4 ≤ 16).trans j.min_measure
  have h2 := (by decide : 2 ≤ 4).trans h4
  have hk : 4*j.degree + 2 ≤ j.measure^3 :=
    Tables.Size.plus h2 (Tables.Size.mul (Tables.Size.one h4)
      (Tables.Size.one j.degree_le_measure)) (Tables.Size.one h2)
  exact (h.upper_size hc).trans ((Nat.pow_le_pow_left hk 5).trans_eq (pow_mul j.measure 3 5).symm)

end GI.Faithful.Ordinary.Frame.UpperEdge
