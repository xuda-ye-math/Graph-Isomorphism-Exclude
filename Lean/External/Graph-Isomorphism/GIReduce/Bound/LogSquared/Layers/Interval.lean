module

public import GIReduce.Bound.LogSquared.Layers.Equations

@[expose] public section

/-!
# The elementary interval in both copies of a two-stage tree

An executed module call lies between the early perfect part and the
abelian leftover of its own frame. For a doubled frame the interval
is taken after the new presentation has been formed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def RawLateJob.Inside : F.RawLateJob ht hd → Prop
  | .layer _ => True
  | .affine q => q.Inside (F.partSlice (some false)) F.leftover

def RawRemaining.Inside : F.RawRemaining ht hd → Prop
  | .direct q => q.Inside
  | .rows _ => True
  | .double _ q => q.Inside

variable (F ht hd) (fee : ℕ)

theorem rawLate_inside (f : F.RawLateAnswers ht hd) (q : F.RawLateJob ht hd)
    (hq : q ∈ (F.rawLate ht hd fee).requests f) : q.Inside := by
  rw [F.rawLate_requests] at hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    trivial
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact Raw.inside F.leftover_inside (F.rawLateInput ht hd fee f) F.leftover_full F.abelianSeries (F.rawAffineAnswers ht hd f) y hy

variable (f : F.RawServices ht hd)

theorem rawDirect_inside (q : F.RawRemaining ht hd)
    (hq : q ∈ F.rawDirectVisits ht hd fee f) : q.Inside := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact F.rawLate_inside ht hd fee (F.rawDirectService ht hd f) y hy

theorem rawDouble_inside (z : GeneratorCoset F.Fiber) (q : F.RawRemaining ht hd)
    (hq : q ∈ F.rawDoubleVisits ht hd fee f z) : q.Inside := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact (F.originalFrame z).rawLate_inside (F.original_top ht z) hd fee
    (F.rawDoubleService ht hd f z) y hy

theorem rawLayers_inside (q : F.RawRemaining ht hd)
    (hq : q ∈ (F.rawLayers ht hd fee).requests f) : q.Inside := by
  rcases F.rawLayers_shape ht hd fee f with h|⟨w,h|⟨z,h⟩⟩
  · exact F.rawDirect_inside ht hd fee f q (h ▸ hq)
  · rw [h,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact F.rawDirect_inside ht hd fee f q hq
    trivial
  rw [h,List.mem_append,List.mem_cons] at hq
  rcases hq with hq|rfl|hq
  · exact F.rawDirect_inside ht hd fee f q hq
  · trivial
  exact F.rawDouble_inside ht hd fee f z q hq

end GI.Faithful.Ordinary.Frame
end
