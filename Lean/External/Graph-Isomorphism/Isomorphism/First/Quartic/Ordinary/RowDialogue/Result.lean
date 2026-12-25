module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Dispatch

@[expose] public section

/-!
# Restoration on every visible ordinary row dialogue

Two fixed initial routines suffice. Given those routines, choose the
two complete arms before the degree, frame or answer history is known.
All post-comparison programs, including the exits and their budgets,
are constructed internally.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.Large.Linear.Engine (Traversal)

def programs (m : ℕ) (t : Raised.Plan) (W : Traversal) (layer first last : Routine) :
    Programs m :=
  ⟨Classical.choice (local_scripts m),layer,first,last,W,t⟩

theorem restoration (m : ℕ) (t : Raised.Plan) (W : Traversal) (layer first last : Routine) :
    ∃ early late : Routine, ∀ {d e k N : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (y : Mixed.Ticket a.R e) (c : Controller),
      c.layers = layer → c.arm .early = early → c.arm .late = late →
      a.credit ≤ N → FrameTable.Pointwise y.frame →
      (a.site y).VisibleLayers m visibleFormat c N →
      Starts (a.site y) first last m (c.layers.fee N) N →
      (a.site y).VisibleComparisons m c N := by
  let p := programs m t W layer first last
  refine ⟨p.firstArm,p.lastArm,?_⟩
  intro d e k N hd U a y c hc he hl hN hp hr hs
  exact Invocation.visibleRows p a y hN hp hc hr hs he hl

end GI.Quartic.OrdinaryRAM.Regular.Comparison

