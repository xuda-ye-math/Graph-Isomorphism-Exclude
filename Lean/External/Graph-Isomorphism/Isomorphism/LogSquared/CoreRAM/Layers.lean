module

public import Isomorphism.LogSquared.CoreRAM.Series
public import GIReduce.Bound.LogSquared.Layers.Interval

@[expose] public section

/-!
# Preservation of the pair ordering in both copies of a raw layer

The first pass uses the original domain. After a doubled request,
apply the same series argument to the new presentation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def RawLateJob.Ordered : F.RawLateJob ht hd → Prop
  | .layer _ => True
  | .affine q => q.task.Ordered

def RawRemaining.Ordered : F.RawRemaining ht hd → Prop
  | .direct q => q.Ordered
  | .rows _ => True
  | .double _ q => q.Ordered

variable (F ht hd) (fee : ℕ)

theorem rawLate_ordered (f : F.RawLateAnswers ht hd) (q : F.RawLateJob ht hd)
    (hq : q ∈ (F.rawLate ht hd fee).requests f) : q.Ordered := by
  rw [F.rawLate_requests] at hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    trivial
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact Raw.ordered F.leftover_inside (F.rawLateInput ht hd fee f) F.leftover_full F.abelianSeries (F.rawAffineAnswers ht hd f) y hy

variable (f : F.RawServices ht hd)

theorem rawDirect_ordered (q : F.RawRemaining ht hd)
    (hq : q ∈ F.rawDirectVisits ht hd fee f) : q.Ordered := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact F.rawLate_ordered ht hd fee (F.rawDirectService ht hd f) y hy

theorem rawDouble_ordered (z : GeneratorCoset F.Fiber) (q : F.RawRemaining ht hd)
    (hq : q ∈ F.rawDoubleVisits ht hd fee f z) : q.Ordered := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact (F.originalFrame z).rawLate_ordered (F.original_top ht z) hd fee
    (F.rawDoubleService ht hd f z) y hy

theorem rawLayers_ordered (q : F.RawRemaining ht hd)
    (hq : q ∈ (F.rawLayers ht hd fee).requests f) : q.Ordered := by
  rcases F.rawLayers_shape ht hd fee f with h|⟨w,h|⟨z,h⟩⟩
  · exact F.rawDirect_ordered ht hd fee f q (h ▸ hq)
  · rw [h,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact F.rawDirect_ordered ht hd fee f q hq
    trivial
  rw [h,List.mem_append,List.mem_cons] at hq
  rcases hq with hq|rfl|hq
  · exact F.rawDirect_ordered ht hd fee f q hq
  · trivial
  exact F.rawDouble_ordered ht hd fee f z q hq

end GI.Faithful.Ordinary.Frame
end
