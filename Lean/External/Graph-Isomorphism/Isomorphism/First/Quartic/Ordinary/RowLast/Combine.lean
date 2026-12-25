module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Tail
public import Isomorphism.First.Quartic.Ordinary.RowLast.Replay
public import Isomorphism.First.Quartic.Ordinary.RowLast.Trace

@[expose] public section

/-!
# Stitching the late initializer together

A confined run never touches the caller's saved root. Its final
register is the input of the continuation. We concatenate these two
traces before using the semantic trace theorem, so no permutation or
deletion of events is needed.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open RowFocus GI.Tasks

variable {t : Raised.Plan}

namespace Events

variable {a : Site} {b : Budget} {n N : ℕ} {w : Bits}

def Delivers (b : Budget) (n N : ℕ) (w : Bits) (e : Events a) :=
  e.answer.length ≤ b.total N ∧
  Run a.visible a.P a.f a.node b.k a.d b.code w e.answer e.visits e.asks n (b.total N)

theorem join {z : Bits} {qs : List (a.R.Request a.t.rules)} (e : Events a)
    (start : ElementaryControl.ConfinedRun a.visible a.f b.k a.d b.short w z qs n N)
    (size : e.answer.length ≤ b.after N)
    (last : Run a.visible a.P a.f a.node b.k a.d b.tail z
      e.answer e.visits e.asks n (b.after N)) :
    Delivers b n N w (e.prepend qs) := by
  have h := Comparison.sequence (start.execute a.P a.node) last
  rw [List.nil_append] at h
  exact ⟨size.trans (b.coverage N).2,h⟩

end Events

namespace Visit

variable (v : Visit t)

variable {b : Budget} {N : ℕ}

theorem deliver (impl : RowTrial.Gives t.rates b.k b.pass)
    (hp : b.power = Invocation.rowExitPower t) (hN : v.a.credit ≤ N)
    {n : ℕ} (h : v.Replays b n N) (hz : v.recorded.wideSize ≤ b.cap N) :
    Events.Delivers b n N v.recorded.v (v.view v.initial) := by
  rw [v.trace]
  have size := v.result_bound h hz
  simp only [recorded,RowTrial.Case.deposit] at size
  obtain ⟨hy,last⟩ := v.tail impl hp hN v.x.arrived size n
  apply Events.join (b := b) _ h hy
  simp only [recorded,RowTrial.Case.deposit]
  exact last

end Visit

def Events.ofPlan {a : Site} (p : Plan a) : Events a :=
  ⟨p.state p.start,p.children,p.external⟩

theorem Events.start {a : Site} (p : Plan a) {b : Budget} {N m A r : ℕ}
    (h : Events.Delivers b (space m p.root.length) N p.root (Events.ofPlan p))
    (cost : b.total N ≤ A*N^r) : Start p ⟨b.code,A,r⟩ b.k m N :=
  ⟨h.1.trans cost,h.2.weaken le_rfl cost⟩

namespace Visit

variable (v : Visit t)

theorem plan_state : Events.ofPlan v.plan = v.view v.initial := by
  simp only [Events.ofPlan,plan,Late.plan,Late.stage,view,initial,
    RowTrial.Case.target,RowTrial.Case.A,RowTrial.Case.B,RowTrial.Case.s,
    RowTrial.Case.row,Rows.Instance.s,Rows.Instance.layer,Layers.Input.stage,x]
  rfl

theorem start {b : Budget} {N m A p : ℕ}
    (h : Events.Delivers b (space m v.recorded.v.length) N v.recorded.v (v.view v.initial))
    (cost : b.total N ≤ A*N^p) : Start v.plan ⟨b.code,A,p⟩ b.k m N := by
  apply Events.start v.plan _ cost
  rw [v.plan_state]
  simp only [recorded] at h
  exact h

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

