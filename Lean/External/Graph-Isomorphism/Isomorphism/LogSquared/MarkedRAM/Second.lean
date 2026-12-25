module

public import Isomorphism.LogSquared.MarkedRAM.Chart
public import Isomorphism.LogSquared.MarkedRAM.Packet
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-! # The optional normalized address and its return -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open GI.LogSquared.Affine (Marker)
namespace Source

variable (u : Source)

abbrev offered : Option u.ChartCoset := u.allowed
abbrev ask := Active.question u.s.q u.w u.mark u.pair
abbrev result (c : u.ChartAnswer) := Active.answer u.s.q u.w u.mark u.pair c

def chartAsk (r : u.Request) := true :: true :: false :: Jobs.tag .chart (u.chartWord r)

def lastLog (c : u.ChartAnswer) : Layers.Script :=
  u.ask.toList.map fun r => (u.chartAsk r,Jobs.response u.Cover.subtype c)

def lastWord (c : u.ChartAnswer) := Jobs.vectorReply u.N (u.result c)

theorem allowed_eq :
    Marker.allowed u.s.gamma u.base u.mark u.π u.readout u.Top.subtype_injective
      u.pair.1 u.pair.2 = u.offered := rfl

theorem ask_eq : u.ask = u.offered.map u.normalized := rfl

theorem lastLog_some (c : u.ChartAnswer) (v : u.ChartCoset) (hv : u.offered = some v) :
    u.lastLog c = [(u.chartAsk (u.normalized v),Jobs.response u.Cover.subtype c)] := by
  rw [lastLog,u.ask_eq,hv]
  rfl

set_option maxHeartbeats 900000 in
theorem lastWord_some (c : u.ChartAnswer) (v : u.ChartCoset) (hv : u.offered = some v) :
    u.lastWord c = Jobs.vectorReply u.N (u.recovered v c) := by
  unfold lastWord result Active.answer Marker.recover Marker.step
  erw [u.allowed_eq,hv]
  rfl

theorem lastLog_none (c : u.ChartAnswer) (hv : u.offered = none) : u.lastLog c = [] := by
  rw [lastLog,u.ask_eq,hv]
  rfl

theorem lastWord_none (c : u.ChartAnswer) (hv : u.offered = none) : u.lastWord c = [false] := by
  unfold lastWord result Active.answer Marker.recover Marker.step
  erw [u.allowed_eq,hv]
  rfl

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
