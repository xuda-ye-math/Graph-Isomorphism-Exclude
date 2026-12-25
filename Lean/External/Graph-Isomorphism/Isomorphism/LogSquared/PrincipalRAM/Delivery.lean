module

public import Isomorphism.LogSquared.PrincipalRAM.Checked
public import Isomorphism.First.Quartic.First.Linear.Jobs.Packet

@[expose] public section

/-!
# The child and table events at a marked principal ticket
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

open Layers GI.FiniteAlgebra.Solvable

def vectorAsk (w : Bits) := true :: true :: true :: false :: Jobs.tag .vector w
def chartAsk (w : Bits) := true :: true :: true :: false :: Jobs.tag .chart w

namespace Source

variable (s : Source)

abbrev TopFits (I : s.Table) := s.task.Permitted s.x.F s.x.ht I
abbrev Short (w : s.Grid) := GridShort s.N s.gamma w

abbrev capacity := (s.task.linearCounts s.x.F s.q.inside s.active).cover
abbrev Fits (v : s.Request) := s.task.LinearFits s.x.F s.q.inside s.active v
abbrev Cell (a : s.Label) := GI.Tables.Answer (stabilizer a)

def compareWord (a : s.Label) (x y : part a) :=
  Jobs.vectorWord (s.component a) (s.relative a) s.x.m x y

def probeMark : s.Mark := (.probe s.base,none)
def topMark (I : s.Table) : s.Mark := (.table I,none)
def requestMark (b : s.Probe) (v : s.Request) : s.Mark := (.preliminary v,b)
def compareMark (a : s.Label) (x y : part a) : s.Mark := (.compare a x y,none)

end Source

/-- Exact input and output records of the four possible ticket types.
The raw answers precede clipping. Unused marked tickets have no constraints. -/
structure Delivery (s : Source) where
  answer : s.Service
  path : s.Mark → Script
  port : GI.LogSquared.Wide.Wire.Sweep.Port
  table : GI.LogSquared.Wide.Wire.LinearPlay.Tables s.q s.active s.x.ht port answer path
  small : ∀ I, GI.Tables.Compact s.x.F.degree (answer (s.topMark I))
  probe : ∃ b : s.Probe,
    path s.probeMark = [(vectorAsk (s.probe s.base), Jobs.response s.overKernel b)] ∧
    answer s.probeMark = Linked.Input.clip s.capacity b
  preliminary : ∀ (b : s.Probe) (v : s.Request), s.Fits v → ∃ c : s.ChartAnswer,
    path (s.requestMark b v) =
      [(chartAsk (s.chartWord b v), Jobs.response s.Cover.subtype c)] ∧
    answer (s.requestMark b v) = Linked.Input.clip s.width c
  compare : ∀ (a : s.Label) (x y : part a), ∃ b : s.Cell a,
    path (s.compareMark a x y) =
      [(vectorAsk (s.compareWord a x y), Jobs.vectorReply (s.component a) b)] ∧
    answer (s.compareMark a x y) = Linked.Input.clip s.capacity b

namespace Delivery

variable {s : Source} (a : Delivery s)

abbrev trace {X : Type} (q : Query s.MarkReply X) := (q.requests a.answer).flatMap a.path
abbrev result {X : Type} (q : Query s.MarkReply X) := q.run a.answer

abbrev top (I : s.Table) : s.TopAnswer := a.answer (s.topMark I)
abbrev sample : s.Probe := a.answer s.probeMark
abbrev chart (b : s.Probe) (v : s.Request) : s.ChartAnswer := a.answer (s.requestMark b v)

theorem short (I : s.Table) : GI.Tables.Compact s.x.F.degree (a.top I) := a.small I

end Delivery

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
