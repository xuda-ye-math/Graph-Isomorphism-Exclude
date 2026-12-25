module

public import GIReduce.Bound.Ordinary.Elementary.Restore
public import GIReduce.Bound.Pass.Requests

@[expose] public section

/-!
# Submitting the large simple equations on a paired section

The service can see the compressed input pair and the maps from each
leaf back to that pair. There is one adaptive dialogue, even though the
leaf problems may have different covers and modules.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Faithful.Inflated GI.Vector.Affine.Large
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]

structure Task (B U : Slice (j.single hd).J) [B.VectorLayer U] (k : ℕ) where
  entry : Entry B U
  leaf : Leaf entry.frame k (j.single hd).measure

abbrev Task.Reply (q : Task B U k) := q.leaf.Reply

def Task.Good (q : Task B U k) := q.leaf.Good

def Task.mass (q : Task B U k) := q.leaf.mass

abbrev Answers (B U : Slice (j.single hd).J) [B.VectorLayer U] (k : ℕ) :=
  ∀ q : Task B U k, q.Reply

abbrev Tree (B U : Slice (j.single hd).J) [B.VectorLayer U] (k : ℕ) :=
  Query (fun q : Task B U k => q.Reply)

namespace Entry

variable (e : Entry B U) (A : AffineSolver d k) (ha : A.Priced b)

def plan : Plan e.frame k (j.single hd).measure b e.job :=
  Vector.Affine.Large.reduce A ha e.job e.size

def queue : Tree B U k (j.single hd).Pairs :=
  (Query.reindex (Reply := Task.Reply) (Task.mk e) (e.plan A ha).tree).bind
    fun r => .done (e.restore r)

variable (f : Answers B U k)

theorem returned : (e.queue A ha).run f =
    e.restore ((e.plan A ha).tree.run fun q => f ⟨e,q⟩) := by
  rw [queue,Query.run_bind,Query.reindex_run]
  rfl

theorem trace : (e.queue A ha).requests f =
    ((e.plan A ha).tree.requests fun q => f ⟨e,q⟩).map (Task.mk e) := by
  rw [queue,Query.requests_bind,Query.reindex_requests]
  exact List.append_nil _

theorem queue_exact (hf : ∀ q ∈ (e.queue A ha).requests f, q.Good (f q)) :
    e.job.Exact ((e.plan A ha).tree.run fun q => f ⟨e,q⟩) := by
  rw [e.trace A ha f] at hf
  exact (e.plan A ha).correct _ fun q hq => hf ⟨e,q⟩ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem queue_short : (j.single hd).ShortList ((e.queue A ha).run f) := by
  rw [e.returned A ha f]
  exact e.restore_short _

theorem queue_mass : (((e.queue A ha).requests f).map Task.mass).sum ≤ e.frame.dimension := by
  rw [e.trace A ha f,List.map_map]
  exact (e.plan A ha).mass _

theorem queue_work : (e.queue A ha).localCost f + rate d (j.single hd).measure b ≤
    budget d (j.single hd).measure b e.frame.dimension := by
  rw [queue,Query.localCost_bind,Query.reindex_cost]
  simp only [Query.localCost,Nat.add_zero]
  exact (e.plan A ha).work _

end Entry
end GI.Faithful.Ordinary.Elementary
