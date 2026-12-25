module

public import GIReduce.Bound.Height.Routes.Polynomial
public import GIReduce.Bound.Ordinary.Elementary.Interval

@[expose] public section

/-!
# The elementary interval in both copies of a two-stage tree

An executed module call lies between the early perfect part and the
abelian leftover of its own frame. For a doubled frame the interval
is taken after the new presentation has been formed.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def LateJob.Inside : F.LateJob ht hd k → Prop
  | .layer _ => True
  | .affine q => q.Inside (F.partSlice (some false)) F.leftover

def Remaining.Inside : F.Remaining ht hd k → Prop
  | .direct q => q.Inside
  | .rows _ => True
  | .double _ q => q.Inside

def Pending.Inside : F.Pending ht hd k → Prop
  | .affine q => q.Inside (F.partSlice (some false)) F.leftover
  | .affineCopy z q =>
    q.Inside ((F.originalFrame z).partSlice (some false)) (F.originalFrame z).leftover
  | _ => True

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

theorem late_inside (f : F.LateAnswers ht hd k) (q : F.LateJob ht hd k)
    (hq : q ∈ (F.late ht hd A ha fee).requests f) : q.Inside := by
  rw [F.late_requests] at hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    trivial
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact abelian_inside ht A ha (F.lateInput ht hd fee f) (F.affineAnswers ht hd f) y hy

variable (f : F.Services ht hd k)

theorem direct_inside (q : F.Remaining ht hd k)
    (hq : q ∈ F.directVisits ht hd A ha fee f) : q.Inside := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact F.late_inside ht hd A ha fee (F.directService ht hd f) y hy

theorem double_inside (z : GeneratorCoset F.Fiber) (q : F.Remaining ht hd k)
    (hq : q ∈ F.doubleVisits ht hd A ha fee f z) : q.Inside := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact (F.originalFrame z).late_inside (F.original_top ht z) hd A ha fee
    (F.doubleService ht hd f z) y hy

theorem layers_inside (q : F.Remaining ht hd k)
    (hq : q ∈ (F.layers ht hd A ha fee).requests f) : q.Inside := by
  rcases F.layers_shape ht hd A ha fee f with h|⟨w,h|⟨z,h⟩⟩
  · exact F.direct_inside ht hd A ha fee f q (h ▸ hq)
  · rw [h,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact F.direct_inside ht hd A ha fee f q hq
    trivial
  rw [h,List.mem_append,List.mem_cons] at hq
  rcases hq with hq|rfl|hq
  · exact F.direct_inside ht hd A ha fee f q hq
  · trivial
  exact F.double_inside ht hd A ha fee f z q hq

end GI.Faithful.Ordinary.Frame
