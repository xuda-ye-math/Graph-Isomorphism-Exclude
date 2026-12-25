module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Instance
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Return

@[expose] public section

/-!
# The physical suffix after the projected table

An empty projected answer terminates immediately. After a successful
projection, pulling the chart answer back changes only the returned
word. It issues no further requests and visits no further children.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Scene

variable (x : Scene)

variable (c : GeneratorCoset x.q.Top)

abbrev follow (z : x.a.Projected) :=
  x.a.afterProjection x.S x.budget x.large x.small x.go x.gate z

abbrev result (z : x.a.Projected) := (x.follow z).body.run x.f
abbrev answer := (x.compare c).body.run x.f

abbrev output (z : x.a.Projected) := vectorReply x.q.child.frame (x.result z)

def Accepted (l : Script) : x.a.Projected → Prop
  | none => l = []
  | some b => (x.comparison b).Certificate l

abbrev records (l : Script) (z : x.a.Projected) :=
  Callback.Records x.W x.P x.f x.node ((x.follow z).visits x.f)
    ((x.follow z).body.requests x.f) l

theorem successful : x.result (some c) = x.q.reply x.gate c (x.answer c) := by
  change ((x.compare c).body.bind (fun a => GI.Query.done (x.q.reply x.gate c a))).run x.f = _
  rw [GI.Query.run_bind,GI.Query.run]

theorem records_success (l : Script) (h : (x.comparison c).observes (x.comparison c).program l) :
    x.records l (some c) := by
  change Callback.Records x.W x.P x.f x.node ((x.compare c).visits x.f)
    (((x.compare c).body.bind (fun a => GI.Query.done (x.q.reply x.gate c a))).requests x.f) l
  rw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
  rw [← x.comparison_eq c]
  exact h

theorem physical (z : x.a.Projected) :
    ∃ l, x.records l z ∧ x.Accepted l z := by
  cases z with
  | none => exact ⟨[],Callback.Records.nil _ _ _ _,rfl⟩
  | some b =>
    obtain ⟨l,h,v⟩ := (x.comparison b).realized (x.clipped b)
    exact ⟨l,x.records_success b l h,v⟩

end Scene

end GI.Quartic.Large.Linear.Jobs.AttachRAM
