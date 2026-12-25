module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Confined
public import Isomorphism.First.Quartic.Ordinary.Elementary.Linear
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect
public import Isomorphism.First.Quartic.Ordinary.Elementary.Words

@[expose] public section

/-!
# Local interfaces below the elementary selector

All three interfaces are restricted to the branch selected at an
actual occurrence. The top routine sees only the flat external
channel. The other routines receive an untagged linear origin or
an untagged perfect seed, and run the corresponding inner dialogue
without any interval, pricing or branch-dispatch wrappers.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

structure Engine where
  external : Routine
  principal : Routine
  orbit : Routine

def Engine.cases (C : Engine) : Cases := ⟨submitter C.external,C.principal,C.orbit⟩

def Engine.routine (C : Engine) := C.cases.routine

abbrev Channel (a : Site) := Wire a.B (fun q : a.R.Request a.t.rules => q.val.Reply)

variable (a : Site) (W : Channel a) (m : ℕ) (c : Controller) (N : ℕ)

def Executes {α : Type} (r : Routine) (word : Bits) (reply : α → Bits) (out : Outcome a α) :=
  Run W a.P a.f a.node m a.d r.code word (reply out.value)
    out.children out.queries (c.layers.fee N) (r.fee N)

structure Underlying (C : Engine) : Prop where
  top : ∀ (x : Window a) (q : x.Question), Live x q →
    ∀ t, q.request.branch = .top t →
      let Q := x.top.run q t
      ConfinedRun W a.f m a.d C.external (topWord a.j.measure q t)
        (Jobs.response (q.request.task.top x.F).range.subtype (Q.run a.f))
        (Q.requests a.f) (c.layers.fee N) N
  linear : ∀ (x : Window a) (q : x.Question) (h : Live x q)
      (ha : ¬ q.request.task.topOnly x.F) v hv, q.request.branch = .active (.linear v hv) ha →
    Executes a W m c N C.principal (activeWord a.j.measure q (.linear v hv))
      (Jobs.vectorReply q.request.task.leaf.frame) (observe a (x.principal q ha h v hv))
  perfect : ∀ (x : Window a) (q : x.Question) (h : Live x q)
      (ha : ¬ q.request.task.topOnly x.F) w hn, q.request.branch = .active (.perfect w hn) ha →
    Executes a W m c N C.orbit (activeWord a.j.measure q (.perfect w hn))
      (Jobs.vectorReply q.request.task.leaf.frame) (observe a (x.orbit q ha h w hn))

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
