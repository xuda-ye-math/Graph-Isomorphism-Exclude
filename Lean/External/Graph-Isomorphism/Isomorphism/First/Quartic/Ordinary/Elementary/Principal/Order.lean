module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.LeafOrder
public import Isomorphism.First.Quartic.Ordinary.Elementary.Window

@[expose] public section

/-!
# The canonical ordering on reached affine tasks

In a live window every affine generator acts on the original pair domain.
The proof follows the queries instead of imposing an order on arbitrary
members of the request type. This also treats the copied frame.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Layer GI.Faithful.Inflated GI.Vector.Affine.Large

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {B U : Slice (j.single hd).J}

def Task.Ordered [B.VectorLayer U] (t : Task B U k) : Prop :=
  t.leaf.frame.points = (j.single hd).pairDomain.points

variable (he : F.Exact) (hu : U.group ≤ F.kernel)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (hb : j.cover.denominator ≤ B.group)

theorem step_order [B.VectorLayer U] (f : Answers B U k) (t : Task B U k)
    (ht : t ∈ (step hb A ha z).requests f) : t.Ordered := by
  rw [step, Query.requests] at ht
  split at ht
  · contradiction
  split at ht
  · rename_i a _ h
    rw [Entry.trace] at ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    let e := Entry.make hb a h
    exact Plan.build_order A ha e.job e.size (Vector.Affine.Frame.Source.start e.frame)
      (fun r => f ⟨e,r⟩) q hq
  · contradiction

theorem Series.ordered (s : Series U B) (f : Call.Answers F hd k)
    (q : Call F hd k) (hq : q ∈ (Series.walk he hu A ha z hb s).requests f) :
    q.request.task.Ordered := by
  induction s with
  | done => contradiction
  | next w v tail ih =>
    rw [Series.walk, Query.requests, Query.requests_bind] at hq
    rcases List.mem_append.mp hq with h|h
    · exact ih (hb.trans w.strict.le) h
    · rw [Call.send, Query.reindex_requests] at h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact step_order A ha _ hb _ r.task
        ((Dispatch.trace F he hb A ha _ _).subset (List.mem_map_of_mem hr))

end GI.Faithful.Ordinary.Elementary

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact} {hd : 5 ≤ d}

def LateJob.Ordered : F.LateJob ht hd k → Prop
  | .layer _ => True
  | .affine q => q.request.task.Ordered

def Remaining.Ordered : F.Remaining ht hd k → Prop
  | .direct q => q.Ordered
  | .rows _ => True
  | .double _ q => q.Ordered

variable (F ht hd) (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

theorem late_ordered (f : F.LateAnswers ht hd k) (q : F.LateJob ht hd k)
    (hq : q ∈ (F.late ht hd A ha fee).requests f) : q.Ordered := by
  rw [F.late_requests] at hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    trivial
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact F.abelianSeries.ordered ht F.leftover_inside A ha (F.lateInput ht hd fee f)
    F.leftover_full (F.affineAnswers ht hd f) y hy

variable (f : F.Services ht hd k)

theorem direct_ordered (q : F.Remaining ht hd k)
    (hq : q ∈ F.directVisits ht hd A ha fee f) : q.Ordered := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact F.late_ordered ht hd A ha fee (F.directService ht hd f) y hy

theorem double_ordered (z : GeneratorCoset F.Fiber) (q : F.Remaining ht hd k)
    (hq : q ∈ F.doubleVisits ht hd A ha fee f z) : q.Ordered := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  exact (F.originalFrame z).late_ordered (F.original_top ht z) hd A ha fee
    (F.doubleService ht hd f z) y hy

theorem layers_ordered (q : F.Remaining ht hd k)
    (hq : q ∈ (F.layers ht hd A ha fee).requests f) : q.Ordered := by
  rcases F.layers_shape ht hd A ha fee f with h|⟨w,h|⟨z,h⟩⟩
  · exact F.direct_ordered ht hd A ha fee f q (h ▸ hq)
  · rw [h,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact F.direct_ordered ht hd A ha fee f q hq
    trivial
  rw [h,List.mem_append,List.mem_cons] at hq
  rcases hq with hq|rfl|hq
  · exact F.direct_ordered ht hd A ha fee f q hq
  · trivial
  exact F.double_ordered ht hd A ha fee f z q hq

end GI.Faithful.Ordinary.Frame

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {a : Site} {x : Window a} {q : x.Question}

theorem Live.point_order (h : Live x q) : q.request.task.Ordered := by
  cases h with
  | direct y hy =>
    exact a.y.frame.layers_ordered a.y.exact a.hd a.S.affine
      a.S.bounded a.fee a.answer (.direct (.affine y)) hy
  | copy z y hy =>
    exact a.y.frame.layers_ordered a.y.exact a.hd a.S.affine
      a.S.bounded a.fee a.answer (.double z (.affine y)) hy

theorem Live.nodup (h : Live x q) : q.request.task.leaf.frame.points.Nodup := by
  rw [show q.request.task.leaf.frame.points = (x.u.single a.hd).pairDomain.points
    from h.point_order]
  exact (x.u.single a.hd).pairDomain.nodup

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
