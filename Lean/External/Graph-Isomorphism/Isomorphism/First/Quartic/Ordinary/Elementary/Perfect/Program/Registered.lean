module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Channel

@[expose] public section

/-!
# The chart port at an actual installation

The branch child is the tracked job of the active seed. Its tag,
request word and result cast reduce to the displayed chart data.
The equality on replies then follows from the rebase calculation.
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

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e)
    (x : Window (a.site y)) (q : x.Question) (h : Live x q)
    (ha : ¬ q.request.task.topOnly x.F)
    (w : q.request.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.request.task.leaf.frame.action q.request.task.leaf.job.f)
    (hs : q.request.branch = .active (.perfect w hn) ha)

abbrev issued : Source := ⟨⟨a.site y,x,q,h,ha⟩,w,hn,hs⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 600000 in
theorem registered : (issued a y x q h ha w hn hs).Registered := by
  intro r hr
  exact ⟨rfl, fun b => (issued a y x q h ha w hn hs).reply_eq b⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
