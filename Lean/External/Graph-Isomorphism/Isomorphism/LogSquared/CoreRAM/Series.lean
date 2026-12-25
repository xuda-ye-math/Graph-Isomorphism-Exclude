module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Order
public import GIReduce.Bound.LogSquared.Affine.RawSeries

@[expose] public section

/-!
# Point order on executed raw affine requests

The elementary step orders the original pair domain. Reindexing and
walking the rest of the series do not change this order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

variable {B U : Slice (j.single hd).J} (hu : U.group ≤ F.kernel)
    (z : (j.single hd).Pairs) (hb : j.cover.denominator ≤ B.group)
    (s : Series U B) (f : Replies F hd)

theorem ordered (q : Item F hd) (hq : q ∈ (walk hu z hb s).requests f) :
    q.task.Ordered := by
  induction s with
  | done => contradiction
  | next w v tail ih =>
    rw [walk,Query.requests,Query.requests_bind] at hq
    rcases List.mem_append.mp hq with h|h
    · exact ih (hb.trans w.strict.le) h
    rw [send,Query.reindex_requests] at h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact step_order (Two.solver d) (Two.priced d (a := 8) le_rfl) _ hb _ r hr

theorem Item.distinct (q : Item F hd) (h : q.task.Ordered) :
    q.task.leaf.frame.points.Nodup := by
  rw [show q.task.leaf.frame.points = (j.single hd).pairDomain.points from h]
  exact (j.single hd).pairDomain.nodup

end GI.LogSquared.Affine.Raw
end
