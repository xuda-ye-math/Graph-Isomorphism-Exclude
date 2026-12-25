module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Layers
public import Isomorphism.First.Quartic.Ordinary.Regular.Exit

@[expose] public section

/-!
# Preparing an exit on a reached ordinary ticket

An upper job and a restoration job obey the same stopping rule. The
positive edge is installed only after the stopping test fails. When
it succeeds the exact short request has the measure of the original
root as its prefix.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Exit

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open GI.Quartic.Large.Replay (record)

structure Engine where
  probe : Program
  process : Program
  A : ℕ
  b : ℕ

def Engine.bound (r : Engine) (N : ℕ) := r.A * N ^ r.b

def Engine.routine (r : Engine) (m : ℕ) : Routine :=
  ⟨code m r.probe r.process,66+95*r.A,r.b⟩

theorem Engine.price (r : Engine) (m : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    66 + 95 * r.bound N ≤ (r.routine m).fee N := by
  change 66 + 95 * (r.A * N ^ r.b) ≤ (66+95*r.A) * N^r.b
  rw [Nat.add_mul,Nat.mul_assoc 95]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN)) _

structure Target (a : Site) where
  v : Internal a.d
  G : Frame v
  exact : G.Exact
  compact : v.Compact
  top : G.topLog ≤ a.y.frame.topLog
  size : v.measure ≤ (Stage.ticketMeasure a.t.a).eval (Scales.mk a.d).P a.y.job.measure
  edge : ¬ G.Reached a.hd → a.y.frame.OrdinaryEdge G a.t.a

namespace Target

variable {a : Site} (x : Target a)

def branch :=
  Raised.route a.go (a.S.scope a.h.paths a.y) (a.S.kit a.j).grant x.G a.hd x.top x.size
    (fun hn => a.y.childPort a.h.paths a.L.X x.G (x.edge hn))

def child (hn : ¬ x.G.Reached a.hd) :=
  (a.y.childPort a.h.paths a.L.X x.G (x.edge hn)).child

def request (hn : x.G.Reached a.hd) : a.R.Request a.t.rules :=
  ⟨(x.G.question a.hd).pureTop,(a.S.scope a.h.paths a.y).allowed
    (a.S.kit a.j).grant x.G a.hd x.top x.size hn⟩

def word := upper a.j.measure x.G

def ask := ShortRead.Second.question a.j.measure (x.G.question a.hd).pureTop

def mark := if x.G.Reached a.hd then true :: x.ask else false :: x.word.input

def read (hn : x.G.Reached a.hd) := (x.request hn).val.wireReply (a.f (x.request hn))

def result (hn : x.G.Reached a.hd) :=
  x.v.encodeReply (x.G.process a.hd a.t.rates.operation (a.f (x.request hn))).1

structure Prepared (r : Engine) (m N : ℕ) : Prop where
  length : x.word.input.length ≤ r.bound N
  test : ∀ w, Batch r.probe (held (k := m) (d := a.d) x.word.input w)
    (held x.mark w) (r.bound N)
  size : ∀ hn, (x.read hn).length ≤ r.bound N
  finish : ∀ hn w, Batch r.process (held (k := m) (d := a.d) (record (x.read hn) x.word.input) w)
    (held (x.result hn) w) (r.bound N)

def upperTarget (a : Site) {v : Internal a.d} (G : Frame v) {n : ℕ}
    (e : a.y.frame.UpperEdge G n) (h : n ≤ 4) : Target a where
  v := v
  G := G
  exact := e.exact a.y.exact
  compact := e.compact
  top := e.top.le
  size := e.in_scope h a.t.a
  edge hn := (Transfer.upper (ht := a.y.exact) (hd := a.hd) G e h hn).edge
    a.S.order a.S.models a.S.estimates

def restoration (a : Site) (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group))
    (q : (a.y.frame.earlyStage a.y.exact).Ticket w) : Target a where
  v := q.job
  G := q.frame
  exact := q.exact_frame
  compact := q.compact
  top := ((a.y.frame.earlyStage a.y.exact).child_controls w q).1
  size := (a.y.frame.earlyStage a.y.exact).child_size w a.S.order q
  edge hn := (Transfer.restore (hd := a.hd) w ⟨q,hn⟩).edge a.S.order a.S.models a.S.estimates

end Target
end Exit

end GI.Quartic.OrdinaryRAM.Regular

