module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Job
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Run
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Return

@[expose] public section

/-!
# A mixed-family chart invocation

All semantic information for the three stages is grouped here. The
formula will use only the packet, the degree and its scale. In
particular, neither the schedule nor the previous oracle history
is supplied to the RAM.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration

open GI.Quartic.OrdinaryRAM
structure Site where
  a : Matching.Stage
  mask : a.x.L.Masked
  size : a.x.measure = a.j.measure
  header : a.header = false :: Codec.nat.put a.j.measure
  good : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)
  w : ℕ
  hw : a.x.L.Bounded w a.x.s
  models : GI.CFSG.Factors
  est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor
  v : a.x.I → ℕ
  adm : ∀ i, Admissible (a.x.K i) (v i)
  pos : 1 ≤ total v
  X : Tariff.Auxiliary.{1}
  A : AuxWire X
  P : (Mixed.family a.R a.e X).Program (fun z : a.R.Request a.t.rules => z.val.Reply)
  node : Mixed.Ticket a.R a.e ⊕ X.Job
  reach : Mixed.Reached a.R a.e (state a.x.K v a.x.Q w a.x.n a.x.s)
  hl : (Mixed.family a.R a.e X).label node =
    (state a.x.K v a.x.Q w a.x.n a.x.s).label
  gate : Prop
  full : gate → a.x.r.Full a.x.q
  normalized : gate → a.x.r.Normalized a.x.q a.x.π a.x.e

namespace Site

variable (y : Site)

abbrev x := y.a.x
abbrev go := y.P.recall y.node
abbrev first := y.x.C.firstTest y.x.r y.x.M
abbrev start := y.a.fragment y.gate y.go y.normalized
abbrev handlers :=
  y.x.cut.enumerationWithMatching y.x.B y.x.gen y.x.gamma y.x.L y.x.geometry y.hw
    y.x.moves y.x.uniform y.models y.est y.adm y.pos y.go y.a.price y.a.hd y.reach y.hl
    y.x.r y.x.M y.full y.start

abbrev piece (z : Stage y.x.H y.x.H y.x.H) := y.handlers.piece z
abbrev Records (z : Stage y.x.H y.x.H y.x.H) (l : Script) :=
  Callback.visible y.A y.P y.a.f y.node ((y.piece z).visits y.a.f) ((y.piece z).body.requests y.a.f) l

abbrev value (z : Stage y.x.H y.x.H y.x.H) := (y.piece z).body.run y.a.f

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
