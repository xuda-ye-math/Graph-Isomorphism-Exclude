module

public import GIReduce.Bound.Ordinary.Elementary.Series

@[expose] public section

/-!
# A common service on a sequence of slices

Every request contains a proof that its upper denominator lies
inside the specified frame kernel. This is essential for using the
supporting factors, and survives changes of the current denominator.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

structure Call (F : Frame j) (hd : 5 ≤ d) (k : ℕ) where
  lower : Slice (j.single hd).J
  upper : Slice (j.single hd).J
  [vector : lower.VectorLayer upper]
  inside : upper.group ≤ F.kernel
  request : Request F lower upper k

attribute [instance] Call.vector

namespace Call

abbrev Reply (q : Call F hd k) := q.request.Reply

def Good (q : Call F hd k) := q.request.Good

noncomputable def order (q : Call F hd k) := Nat.card q.request.task.leaf.frame.V

abbrev Answers (F : Frame j) (hd : 5 ≤ d) (k : ℕ) :=
  ∀ q : Call F hd k, q.Reply

abbrev Tree (F : Frame j) (hd : 5 ≤ d) (k : ℕ) :=
  Query (fun q : Call F hd k => q.Reply)

variable {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (he : F.Exact) (hb : j.cover.denominator ≤ B.group) (hu : U.group ≤ F.kernel)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (f : Answers F hd k)

noncomputable def send : Tree F hd k (j.single hd).Pairs :=
  Query.reindex (Reply := Reply) (Call.mk B U hu) (dispatch F he hb A ha z)

def localAnswers : Service F B U k := fun q => f ⟨B,U,hu,q⟩

theorem valid (hz : (j.single hd).Valid U z)
    (hf : ∀ r ∈ (send he hb hu A ha z).requests f, r.Good (f r)) :
    (j.single hd).Valid B ((send he hb hu A ha z).run f) := by
  rw [send,Query.reindex_run]
  rw [send,Query.reindex_requests] at hf
  apply Dispatch.valid F he hb A ha z (localAnswers hu f) hz
  exact fun r hr => hf _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

theorem short : (j.single hd).ShortList ((send he hb hu A ha z).run f) := by
  rw [send,Query.reindex_run]
  exact Dispatch.short F he hb A ha z _

theorem product :
    (((send he hb hu A ha z).requests f).map order).prod ≤ Nat.card (B.factor U) := by
  rw [send,Query.reindex_requests,List.map_map,← B.width_eq U v.strict.le]
  exact Dispatch.product_bound F he hb A ha z (localAnswers hu f)

theorem count : ((send he hb hu A ha z).requests f).length ≤
    callPrice.eval (Scales.mk d).P j.measure := by
  rw [send,Query.reindex_requests,List.length_map]
  exact Dispatch.calls F he hb A ha z _

theorem priced : (send he hb hu A ha z).localCost f ≤
    (Dispatch.price b).eval (Scales.mk d).F j.measure := by
  rw [send,Query.reindex_cost]
  exact Dispatch.priced F he hb A ha z _

end Call
end GI.Faithful.Ordinary.Elementary
