module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Branch
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Consume

@[expose] public section

/-!
# Prefixes of the leaf dialogue

The transcript is split at a caller-supplied boundary. A suffix can
contain data of later affine leaves only after this dialogue finishes.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Trace (v : Site) (k : ℕ) where
  answers : Answers v.x k
  pre : List (Job v.x k)
  rem : List (Job v.x k)
  tail : Bits
  paused : rem ≠ [] → tail = []

namespace Trace

variable {v : Site} {k : ℕ} (t : Trace v k) (q : Leaf v k)

def input := tape v.x t.answers t.pre ++ t.tail

def follows := t.pre ++ t.rem = (v.leaf q).requests t.answers

def output := event (Driver.frame (result v q t.answers) ++ t.tail) (questions v.x t.rem)

end Trace

variable {α : Type} {Γ : Formula.Context α} {k : ℕ}
    {v : α → Site} {q : ∀ a, Leaf (v a) k}
variable {l : ∀ a, Trace (v a) k}
    (hl : ∀ a, (l a).follows (q a))
    (hw : Word Γ (fun a => (l a).input))

include hl hw

theorem solved (a : ∀ i, (q i).job.Reply)
    (h : ∀ i, (task (v i) (q i)).screen.out = .inl (a i))
    (ha : Word Γ (fun i => Jobs.vectorReply (q i).frame (a i).answer)) :
    Word Γ (fun i => (l i).output (q i)) := by
  have hz (i) := immediate (v i) (q i) (l i).answers (h i)
  apply completed (fun i => (v i).x) (fun i => (l i).answers)
    (fun i => (l i).pre) (fun i => (l i).rem) (fun i => (l i).tail)
    (fun i => result (v i) (q i) (l i).answers) hw
  · exact fun i => (hl i).trans (hz i).1
  · exact ha.congr fun i => (hz i).2.symm

theorem forward (r : ∀ a, Job (v a).x k)
    (hr : ∀ a, ((v a).leaf (q a)).requests (l a).answers = [r a])
    (ask : Word Γ (fun a => (Jobs.affinePacket (v a).x.m (r a)).input))
    (restore : ∀ {β : Type} (e : β → α),
      Word (Γ.reindex e) (fun z =>
        (Jobs.affinePacket (v (e z)).x.m (r (e z))).reply ((l (e z)).answers (r (e z)))) →
      Word (Γ.reindex e) (fun z => result (v (e z)) (q (e z)) (l (e z)).answers)) :
    Word Γ (fun a => (l a).output (q a)) :=
  consume (fun a => (v a).x) (fun a => (l a).answers)
    (fun a => (l a).pre) (fun a => (l a).rem) (fun a => (l a).tail)
    (fun a => result (v a) (q a) (l a).answers) hw r
    (fun a => (hl a).trans (hr a)) (fun a => (l a).paused) ask restore

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
