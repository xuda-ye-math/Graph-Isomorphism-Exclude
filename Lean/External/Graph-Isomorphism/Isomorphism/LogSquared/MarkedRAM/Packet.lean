module

public import GIReduce.Bound.LogSquared.Active.Layout
public import Isomorphism.First.Quartic.Ordinary.Residual.Mixed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Packet

@[expose] public section

/-! # The marked chart message over its short permutation domain -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.Affine.Raw (Item)

variable {d l : ℕ} {j g : Internal d} {H : Frame g} {R : Frame j} {hd : 5 ≤ d}

def basis (q : Item H hd) (z : q.task.leaf.job.Seed) (r : Active.Mark q z) :=
  (z.orbitGenerators (q.task.gamma H) (q.task.orbitProjection H)).map
    (Active.shortMap q z r).rangeRestrict

def payload (m : ℕ) (q : Item H hd) (z : q.task.leaf.job.Seed) (r : Active.Mark q z)
    (a : Active.Question q z r) : Jobs.Packet a.Reply :=
  Jobs.chartPacket (Active.presentation q z r) (Active.layout q z r)
    (basis q z r) (q.task.top H).range.subtype m (q.task.gamma H).length a

def packet (v : Active.Packet R l hd) : Jobs.Packet v.Reply :=
  payload j.measure v.item v.seed v.mark v.request

def wire (R : Frame j) (l : ℕ) (hd : 5 ≤ d) : AuxWire (Active.packets R l hd) :=
  ⟨fun v => (packet v).input,fun v => (packet v).output⟩

theorem emits (v : Active.Packet R l hd) : (wire R l hd).input v =
    Jobs.tag .chart (packet v).word := rfl

theorem receives (v : Active.Packet R l hd) (c : v.Reply) :
    (wire R l hd).output v c = Jobs.response (Active.Cover v.item v.seed v.mark).subtype c := by
  change Jobs.chartReply (Active.presentation v.item v.seed v.mark) c = _
  rw [Jobs.chartReply,Active.view]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
