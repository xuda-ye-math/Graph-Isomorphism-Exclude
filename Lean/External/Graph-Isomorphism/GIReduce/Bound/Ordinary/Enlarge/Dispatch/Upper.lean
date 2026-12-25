module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Reach
public import GIReduce.Bound.Height.Second.Drop

@[expose] public section

/-!
# The four final upper edges of S2

A final quotient can be direct or paired, on the original or
the doubled frame. The intermediate doubled frame is not a
separate task. The copy factor bounds the degree and mass, and
each local width is bounded by the width before doubling.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

structure UpperEdge {u : Internal d} (H : Frame u) (copies : ℕ) : Prop where
  exact : F.Exact → H.Exact
  compact : u.Compact
  cover : u.degree = copies * j.degree
  top : H.topLog = F.topLog
  retainedTop : H.degree = F.degree
  localOrder : H.maxLog ≤ F.maxLog
  width : H.localRecord.width ≤ F.localRecord.width
  mass : H.taskMass ≤ copies * F.taskMass
  gap : 0 < H.taskMass → H.taskPotential + 1 ≤ F.taskPotential

theorem direct_edge : F.UpperEdge F.direct 1 where
  exact h := F.upper_top_kernel _ F.bundled_witness (Eq.ge h)
  compact := F.witnessSlice.upper_compact _
  cover := (one_mul _).symm
  top := rfl
  retainedTop := rfl
  localOrder := by
    apply Finset.sup_le
    intro i _
    exact (F.upper_local _ F.bundled_witness i).trans (F.local_le i)
  width := le_rfl
  mass := (F.upper_taskMass _ F.bundled_witness).trans_eq (one_mul _).symm
  gap := F.direct_lower

variable (z : GeneratorCoset F.Fiber)

theorem paired_edge : F.UpperEdge (F.paired z) 2 where
  exact h := F.paired_top_kernel _ F.bundled_witness z (Eq.ge h)
  compact := F.paired_compact _ _ _ z
  cover := F.paired_degree _ _ _ z
  top := F.paired_top _ F.bundled_witness z
  retainedTop := rfl
  localOrder := F.paired_maxLog _ F.bundled_witness z
  width := F.paired_width _ F.bundled_witness z
  mass := F.double_taskMass z _ F.bundled_witness
  gap := F.paired_lower z

theorem through_copy {u : Internal d} {H : Frame u} {copies : ℕ}
    (h : (F.originalFrame z).UpperEdge H copies) : F.UpperEdge H (copies*2) where
  exact h0 := h.exact (F.original_top h0 z)
  compact := h.compact
  cover := by
    have h0 : (F.originalPair z).degree = 2 * j.degree := F.paired_degree _ _ _ z
    rw [h.cover,h0,mul_assoc]
  top := h.top.trans (F.paired_top _ F.bundled_start z)
  retainedTop := h.retainedTop
  localOrder := h.localOrder.trans (F.paired_maxLog _ F.bundled_start z)
  width := h.width.trans (F.paired_width _ F.bundled_start z)
  mass := h.mass.trans ((Nat.mul_le_mul_left _ (F.original_mass_le z)).trans_eq
    (mul_assoc _ _ _).symm)
  gap hp := (h.gap hp).trans (F.original_potential z)

theorem copy_direct_edge : F.UpperEdge (F.originalFrame z).direct 2 :=
  F.through_copy z (F.originalFrame z).direct_edge

theorem copy_paired_edge (y : GeneratorCoset (F.originalFrame z).Fiber) :
    F.UpperEdge ((F.originalFrame z).paired y) 4 :=
  F.through_copy z ((F.originalFrame z).paired_edge y)

end GI.Faithful.Ordinary.Frame
