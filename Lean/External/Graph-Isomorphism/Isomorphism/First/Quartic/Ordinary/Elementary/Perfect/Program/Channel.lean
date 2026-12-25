module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Complete
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Compile
public import Isomorphism.First.Quartic.Ordinary.Elementary.Services

@[expose] public section

/-!
# The physical channel of a perfect equation

Ordinary requests use the self bridge. The sole other ticket type
calls a tracked orbit job. The displayed input and output of this
port will be checked at the actual installation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

namespace Source

variable (u : Source)

abbrev eqn := u.s.x.orbitEquation u.s.q u.s.active u.w u.hn
abbrev bridge := u.s.a.R.self_bridge u.s.a.t.rules
abbrev Ticket := OrbitTicket u.s.a.R u.s.a.t.rules u.Cover

abbrev routes : OrbitSolver.Routes u.s.a.B u.s.a.node u.Cover :=
  u.s.x.orbitRoutes u.eqn u.s.live.inside u.w u.hn

abbrev submitted : Query (fun z : u.Ticket => z.Reply) u.N.Raw :=
  u.s.x.orbitDialogue u.eqn u.w u.hn

abbrev answers := u.routes.answer u.bridge u.s.a.go u.s.a.f

abbrev readChart : u.service := fun r => u.answers (.preliminary r)

abbrev path := u.submitted.requests u.answers

abbrev incoming := Orbit.incoming u.routes u.bridge u.s.a.visible

abbrev outgoing := Orbit.outgoing u.routes u.bridge u.s.a.P u.s.a.f u.s.a.visible

abbrev wireEvent (z : u.Ticket) := (u.incoming z,u.outgoing z)

theorem admissible (z : u.Ticket) (hz : z ∈ u.path) : u.routes.allowed z :=
  u.s.x.orbit_allowed u.eqn u.s.live.inside u.w u.hn z hz

theorem self (z : u.s.a.R.Request u.s.a.t.rules) :
    u.answers (.ordinary z) = u.s.a.f z := rfl

theorem ordinary_message (z : u.s.a.R.Request u.s.a.t.rules) :
    u.wireEvent (.ordinary z) = Promoted.message u.header u.s.a.f z := rfl

def Registered : Prop :=
  ∀ (r : u.Request) (hr : u.routes.fits r),
    let p := u.routes.port r hr
    true :: u.s.a.visible.input (u.s.a.B.next u.s.a.node p.child) = u.chartAsk r ∧
      ∀ b, u.s.a.visible.output (u.s.a.B.next u.s.a.node p.child) b =
        Jobs.response u.Cover.subtype (cast p.result b)

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
