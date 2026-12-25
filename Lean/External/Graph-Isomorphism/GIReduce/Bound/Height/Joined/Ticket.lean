module

public import GIReduce.Bound.Height.Joined.Pair

@[expose] public section

/-!
# The two possible supported restoration requests

The coset is a coset of pairs, so each restoration can be followed
by pullback inside exactly the same set of pairs. Either question
comes with a complete ordinary frame, a compact request and a
uniform potential drop on positive mass.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Side.Join

open GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ}

inductive Ticket (J : A.Join B Φ) where
  | first (z : GeneratorCoset (A.Product B))
  | second (z : GeneratorCoset (A.Product B))

namespace Ticket

variable {J : A.Join B Φ}

def job : J.Ticket → Internal d
  | .first z => J.first.request (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | .second z => J.second.request (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

def frame : (t : J.Ticket) → Frame t.job
  | .first z => J.first.frame (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | .second z => J.second.frame (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

abbrev Reply (t : J.Ticket) := t.job.Reply

theorem exact_frame (t : J.Ticket) : t.frame.Exact := by
  cases t with
  | first z => exact J.first.frame_exact (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | second z => exact J.second.frame_exact (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

theorem compact (t : J.Ticket) : t.job.Compact := by
  cases t with
  | first z => exact J.first.request_compact (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | second z => exact J.second.request_compact (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

theorem size (t : J.Ticket) : t.job.measure ≤ (s+n+2)^5 := by
  cases t with
  | first z => exact J.first.request_size (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | second z => exact J.second.request_size (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

theorem top (t : J.Ticket) : t.frame.topLog = Nat.clog 2 (Nat.card Q) := by
  cases t with
  | first z => exact J.first.frame_top (z.project (MonoidHom.fst A.projection.hull B.projection.hull))
  | second z => exact J.second.frame_top (z.project (MonoidHom.snd A.projection.hull B.projection.hull))

theorem drop (t : J.Ticket) (hm : 0 < t.frame.taskMass) :
    t.frame.taskPotential + 1/64 ≤ Φ := by
  cases t with
  | first z => exact J.first.frame_drop (z.project (MonoidHom.fst A.projection.hull B.projection.hull)) hm
  | second z => exact J.second.frame_drop (z.project (MonoidHom.snd A.projection.hull B.projection.hull)) hm

def restore : (t : J.Ticket) → t.Reply → Answer (A.Product B)
  | .first z => J.first.pull (A.covers B) (MonoidHom.fst A.projection.hull B.projection.hull) z
  | .second z => J.second.pull (A.covers B) (MonoidHom.snd A.projection.hull B.projection.hull) z

theorem short (t : J.Ticket) (r : t.Reply) :
    Tables.Compact ((s+n)+(s+n)) (t.restore r) := by
  cases t with
  | first z => exact J.first.pull_short (A.covers B) (MonoidHom.fst A.projection.hull B.projection.hull) z r
  | second z => exact J.second.pull_short (A.covers B) (MonoidHom.snd A.projection.hull B.projection.hull) z r

end Ticket

end GI.Faithful.Linked.Presented.Side.Join
