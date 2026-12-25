module

public import GIReduce.Bound.Enumeration.Ordinary.Attachment
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Packet
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Dialogue
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection

@[expose] public section

/-!
# An attachment at a valid ordinary invocation

The scene records the semantic data of a call. Its visible fields
are only the short header and the unmodified attachment packet.
In particular the proof of the gate is not tested by the program.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Scene where
  q : Join.Query
  hd : 5 ≤ q.d
  k : ℕ
  rules : Rules
  S : Core q.t hd k
  budget : Bounds q.t q.e (lateTable q.t) rules
  large : 126 ≤ q.t.a
  small : GI.Abelian.Preliminary.total q.a.weights ≤ 2 * q.R.maxLog
  gate : q.a.gate
  P : Plan q.R q.t q.e hd k
  f : q.R.ShortAnswers q.t.rules
  valid : ∀ z : q.R.Request q.t.rules, z.val.Good (f z)

namespace Scene

variable (x : Scene)

abbrev a : FullAttachment x.q.R x.q.t x.q.e := x.q.a
abbrev family := Jobs.family x.q.R x.q.t x.q.e x.hd x.k
abbrev job : (extraJobs x.q.R x.q.t x.q.e x.hd x.k).Job := .inr (.inr x.a)
abbrev node : x.family.Node := .inr x.job
abbrev go : x.a.Callback x.hd x.k := x.P.recall x.node
abbrev W := Visible.visibleWire x.q.R x.q.t x.q.e x.hd x.k
abbrev Label := Wire.Label x.family (x.q.R.Request x.q.t.rules) x.node
abbrev message (y : x.Label) := (x.W.ask x.node y, x.W.reply x.P x.f x.node y)
abbrev step : Step x.P x.job := x.a.action x.S x.budget x.large x.small x.go

abbrev header : Bits := false :: Codec.nat.put x.q.j.measure

abbrev projection := x.a.projectedProgram x.S x.budget x.gate
abbrev projected := x.projection.run x.f

def front : TableRAM.Call where
  d := x.q.d
  s := x.q.dimension
  G := (x.a.parent.problem.visible x.a.system).range
  R := x.a.projectedTop
  t := x.a.projectedTable x.gate
  r := x.q.t.rates
  T := x.S.tables
  j := x.q.j
  F := x.q.R
  c := x.q.t.rules
  mode := .direct
  support := x.a.projectedLimits x.S x.budget x.gate
  f := x.f
  header := x.header

end Scene

structure Given {α : Type} (Γ : Formula.Context α) (x : α → Scene) : Prop where
  degree : Num Γ (fun i => (x i).q.d)
  scale : Num Γ (fun i => GI.Quartic.OrdinaryRAM.Timing.work (x i).q.d)
  data : Join.Data Γ (fun i => (x i).q)

end GI.Quartic.Large.Linear.Jobs.AttachRAM
