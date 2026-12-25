module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Interface

@[expose] public section

/-!
# The exact request and reply of a routed leaf

The classifier creates at most one request. Reindexing into the
ordinary service preserves its answer type and all three branch maps.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

abbrev task (v : Site) {k : ℕ} (q : Leaf v k) : Task v.B v.U k :=
  ⟨v.e,q⟩

variable (v : Site) {k : ℕ} (q : Leaf v k) (f : Answers v.x k)

abbrev Wide := q.job.WideOrbit (cap v.x.j v.x.hd)

def ask (w : Wide v q) (b : Elementary.Branch (task v q) v.x.F) : Job v.x k :=
  ⟨v.B,v.U,v.inside,⟨task v q,w,b⟩⟩

theorem immediate {a : q.job.Reply} (h : (task v q).screen.out = .inl a) :
    ((v.leaf q).requests f = []) ∧ result v q f = Jobs.vectorReply q.frame a.answer := by
  have he : (task v q).classify v.x.F v.x.ht = .inl a := by
    rw [Task.classify,h]
  unfold result Site.leaf
  rw [Query.reindex_requests,Query.reindex_run,Task.route,Query.requests,Query.run]
  unfold task at he
  rw [he]
  exact ⟨rfl,rfl⟩

theorem pending (w : Wide v q) (b : Elementary.Branch (task v q) v.x.F)
    (h : (task v q).classify v.x.F v.x.ht = .inr ⟨⟨task v q,w,b⟩,rfl⟩) :
    (v.leaf q).requests f = [ask v q w b] ∧
      result v q f = Jobs.vectorReply q.frame (b.restore (f (ask v q w b))) := by
  unfold result Site.leaf
  rw [Query.reindex_requests,Query.reindex_run,Task.route,Query.requests,Query.run]
  unfold task at h
  rw [h]
  exact ⟨rfl,rfl⟩

variable (z : q.job.Shape) (w : PLift (Wide v q))
    (h : (task v q).screen.out = .inr (z,w))
include h

theorem restricted (ht : (task v q).topOnly v.x.F) :
    let t := (task v q).through v.x.F v.x.ht z ht
    (v.leaf q).requests f = [ask v q w.down (.top t)] ∧
      result v q f = Jobs.vectorReply q.frame (t.pull (f (ask v q w.down (.top t)))) := by
  apply pending v q f w.down (.top ((task v q).through v.x.F v.x.ht z ht))
  rw [Task.classify,h]
  dsimp only
  rw [dite_eq_left ht]

theorem active (ht : ¬ (task v q).topOnly v.x.F) :
    (v.leaf q).requests f = [ask v q w.down (.active z ht)] ∧
      result v q f = Jobs.vectorReply q.frame (f (ask v q w.down (.active z ht))) := by
  apply pending v q f w.down (.active z ht)
  rw [Task.classify,h]
  dsimp only
  rw [dite_eq_right ht]

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
