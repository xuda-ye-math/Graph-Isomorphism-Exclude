module

public import GIReduce.Bound.Ordinary.Enlarge.Agreement
public import GIReduce.Bound.Ordinary.Enlarge.Pull

@[expose] public section

/-!
# Exact requests for both restorations

Each label stores the full correlated coset before projection.
The side determines both the request and its ordinary frame.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

def oldLeft : Set (A.Pairs B) :=
  (A.left B) ⁻¹' (A.E.P.lift.range : Set A.Hull)

def oldRight : Set (A.Pairs B) :=
  (A.right B) ⁻¹' (B.E.P.lift.range : Set B.Hull)

inductive Ticket where
  | first (z : GeneratorCoset (A.Pairs B))
  | second (z : GeneratorCoset (A.Pairs B))

namespace Ticket

variable {A B}

def job : A.Ticket B → Internal d
  | .first z => A.E.request (z.project (A.left B))
  | .second z => B.E.request (z.project (A.right B))

def frame : (q : A.Ticket B) → Ordinary.Frame q.job
  | .first z => A.E.frame (z.project (A.left B))
  | .second z => B.E.frame (z.project (A.right B))

abbrev Reply (q : A.Ticket B) := q.job.Reply

theorem exact_frame (q : A.Ticket B) : q.frame.Exact := by
  cases q
  · exact A.E.frame_exact _
  · exact B.E.frame_exact _

theorem size (q : A.Ticket B) : q.job.measure ≤ (s+n+2)^5 := by
  cases q
  · exact A.E.request_size _
  · exact B.E.request_size _

theorem compact (q : A.Ticket B) : q.job.Compact := by
  cases q
  · exact A.E.request_compact _
  · exact B.E.request_compact _

theorem top (q : A.Ticket B) : q.frame.topLog = Nat.clog 2 (Nat.card Q) := by
  cases q
  · exact A.E.frame_top _
  · exact B.E.frame_top _

def restore : (q : A.Ticket B) → q.Reply → Answer (A.Pairs B)
  | .first z, r => A.E.pull (A.pairNumbered B) (A.left B) z r
  | .second z, r => B.E.pull (A.pairNumbered B) (A.right B) z r

theorem short (q : A.Ticket B) (r : q.Reply) :
    Tables.Compact ((s+n)+(s+n)) (q.restore r) := by
  cases q
  · exact A.E.pull_short _ _ _ r
  · exact B.E.pull_short _ _ _ r

end Ticket

end GI.Faithful.Linked.Presented.Side
