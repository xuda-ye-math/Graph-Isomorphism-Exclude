module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Start
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Price

@[expose] public section

/-!
# A common restoration engine for the actual ordinary channel

Each plan starts with the same saved-register limit as the surrounding
layer execution. Both exits are priced on the original invocation. A
duplicate changes the input frame but uses the same late program.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.Large.Linear
open Regular Regular.Comparison

namespace Regular.Comparison

structure Programs (m : ℕ) where
  scripts : LocalScripts m
  layer : Routine
  first : Routine
  last : Routine
  traversal : GI.Quartic.Large.Linear.Engine.Traversal
  plan : Raised.Plan

namespace Programs

variable {m : ℕ} (p : Programs m)

def exits := Regular.Exit.engine p.traversal m (Invocation.rowExitPower p.plan)
def earlyCosts := costs p.plan p.layer p.first p.exits m
def lateCosts := costs p.plan p.layer p.last p.exits m
def early := p.earlyCosts.engine p.scripts.early
def late := p.lateCosts.engine p.scripts.late
def firstArm := p.early.routine m (p.exits.routine m).code
def lastArm := p.late.routine m (p.exits.routine m).code

end Programs
end Regular.Comparison

namespace Invocation

variable {d e k m N : ℕ} {hd : 5 ≤ d} (p : Programs m)
    {U : Installation p.plan e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e)
    (hN : a.credit ≤ N) (hp : FrameTable.Pointwise y.frame) {c : Controller}
    (hc : c.layers = p.layer)
    (hr : (a.site y).VisibleLayers m visibleFormat c N)
    (hs : Starts (a.site y) p.first p.last m (c.layers.fee N) N)

include hN hp hc hr hs

theorem rowInputs :
    Inputs (a.site y) p.early p.late p.exits m (c.layers.fee N) N := by
  constructor
  · intro w hw
    refine p.earlyCosts.ready p.exits (p.scripts.first _ hp w) (a.rowCapacity hN)
      (a.rowRoot y hN p.layer p.first p.exits hc hr (.rows w) hw) ?_ ?_ (hs.first w hw)
    · intro i _
      exact a.rowResponse y hN p.layer p.first p.exits m
        (Early.exit (a.site y) w i) (le_max_left _ _)
    exact fun i _ => a.earlyExits y hN p.traversal m w i
  · intro w hw
    let v := Late.direct (a.site y) w
    refine p.lateCosts.ready p.exits (p.scripts.direct _ hp w) (a.rowCapacity hN)
      (a.rowRoot y hN p.layer p.last p.exits hc hr (.direct (.layer (.rows w))) hw)
      ?_ ?_ (hs.direct w hw)
    · intro i _
      exact a.rowResponse y hN p.layer p.last p.exits m (v.exit i) (le_max_right _ _)
    exact fun i _ => a.lateExits y hN p.traversal m v i
  intro z w hw
  let v := Late.copy (a.site y) z w
  refine p.lateCosts.ready p.exits (p.scripts.copy _ hp z w) (a.rowCapacity hN)
    (a.rowRoot y hN p.layer p.last p.exits hc hr (.double z (.layer (.rows w))) hw)
    ?_ ?_ (hs.copy z w hw)
  · intro i _
    exact a.rowResponse y hN p.layer p.last p.exits m (v.exit i) (le_max_right _ _)
  exact fun i _ => a.lateExits y hN p.traversal m v i

theorem visibleRows (he : c.arm .early = p.firstArm) (hl : c.arm .late = p.lastArm) :
    (a.site y).VisibleComparisons m c N := by
  have hn := (by decide : 1 ≤ 2).trans (a.two hN)
  exact performs (a.rowInputs p y hN hp hc hr hs) hn he hl
    (p.earlyCosts.exits _ hn) (p.lateCosts.exits _ hn)

end Invocation
end GI.Quartic.OrdinaryRAM

