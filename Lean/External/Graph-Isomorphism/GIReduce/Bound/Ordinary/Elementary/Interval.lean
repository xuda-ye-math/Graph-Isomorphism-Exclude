module

public import GIReduce.Bound.Ordinary.Elementary.Leftover

@[expose] public section

/-!
# Every executed residual call belongs to the original interval

The predicates on a call include both of its actual slices. The
solver may choose the particular simple quotient adaptively without
losing either endpoint bound.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {B U : Slice (j.single hd).J} (he : F.Exact) (hu : U.group ≤ F.kernel)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (hb : j.cover.denominator ≤ B.group) (s : Series U B) (f : Call.Answers F hd k)

def Call.Inside (B U : Slice (j.single hd).J) (q : Call F hd k) : Prop :=
  B.group ≤ q.lower.group ∧ q.upper.group ≤ U.group

theorem Series.inside (q : Call F hd k) (hq : q ∈ (Series.walk he hu A ha z hb s).requests f) :
    q.Inside B U := by
  induction s with
  | done => contradiction
  | next w v tail ih =>
    rw [Series.walk,Query.requests,Query.requests_bind] at hq
    rcases List.mem_append.mp hq with h|h
    · have hi := ih (hb.trans w.strict.le) h
      exact ⟨w.strict.le.trans hi.1,hi.2⟩
    · rw [Call.send,Query.reindex_requests] at h
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact ⟨le_rfl,w.small⟩

theorem abelian_inside (q : Call F hd k)
    (hq : q ∈ (F.abelianPairs he hd A ha z).requests f) :
    q.Inside (F.partSlice (some false)) F.leftover :=
  F.abelianSeries.inside he F.leftover_inside A ha z F.leftover_full f q hq

end GI.Faithful.Ordinary.Elementary
