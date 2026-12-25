module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Plan

@[expose] public section

/-!
# Running the layered reduction in a frame chosen by its caller

The local routing theorem is used on a snapshot of callback results.
The executable dialogue has no access to this snapshot and asks all
its questions through the supplied bridge and the actual callbacks.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {a k b : ℕ} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    (A : GI.Faithful.Inflated.AffineSolver d k) (ha : A.Priced b) (fee : ℕ)
    (L : Router u a r c)
    (recursiveCalls : ∀ p : F.Pending ht hd k, R.ShortProgram C p.Reply)
    (f : R.ShortAnswers C)


def network : B.Replay recursiveCalls u.Reply :=
  substitute (F.layers ht hd A ha fee) (B.route L recursiveCalls)

theorem network_view : (B.network A ha fee L recursiveCalls).view f =
    F.routed ht hd A ha fee L (snapshot recursiveCalls f) := by
  have he := funext (fun q => (B.route_local L recursiveCalls f q).1)
  dsimp only [network,substitute]
  erw [he]
  rfl

theorem network_visits : (B.network A ha fee L recursiveCalls).visits f =
    F.visited ht hd A ha fee L (snapshot recursiveCalls f) (B.see f) := by
  have he := funext (fun q => (B.route_local L recursiveCalls f q).1)
  have hv := funext (fun q => (B.route_local L recursiveCalls f q).2)
  dsimp only [network,substitute,simulate]
  erw [he,hv]
  rfl

theorem network_inside (p : F.Pending ht hd k)
    (hp : p ∈ (B.network A ha fee L recursiveCalls).visits f) : p.Inside :=
  F.visited_inside ht hd A ha fee L _ (B.see f) p (B.network_visits _ _ _ _ _ _ ▸ hp)

theorem network_valid (hf : ValidShort f (B.network A ha fee L recursiveCalls).body)
    (hr : ∀ p ∈ (B.network A ha fee L recursiveCalls).visits f,
      ValidShort f (recursiveCalls p) → p.Good ((recursiveCalls p).run f)) :
    u.Good ((B.network A ha fee L recursiveCalls).body.run f) := by
  obtain ⟨hg,hv⟩ := (B.network A ha fee L recursiveCalls).safe f hf
  rw [Replay.equal,B.network_view]
  rw [B.network_view] at hg
  rw [B.network_visits] at hr hv
  apply F.routed_good ht hd A ha fee L (snapshot recursiveCalls f) (B.see f) hg
  exact fun p hp _ => hr p hp (hv p hp)

theorem network_short :
    Tables.Compact u.degree ((B.network A ha fee L recursiveCalls).body.run f) := by
  rw [Replay.equal,B.network_view]
  exact F.routed_short _ _ _ _ _ _ _ _

end GI.Faithful.Ordinary.Frame.Bridge
