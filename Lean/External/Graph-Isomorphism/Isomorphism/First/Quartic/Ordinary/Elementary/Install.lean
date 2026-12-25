module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Dispatch
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Arms

@[expose] public section

/-!
# The active arm of the visible regular presentation

The elementary payload has its own top images. Both ordinary windows
use the same routine and share the same physical channel.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

abbrev Services (a : Site) (m : ℕ) (c : Controller) (N : ℕ) (C : Engine) :=
  Underlying a a.visible m c N C

variable {a : Site} {m N : ℕ} {c : Controller} {C : Engine}

theorem Services.equations (S : Services a m c N C) (hN : 1 ≤ N)
    (hc : c.arm .active = C.routine) : a.VisibleEquations m c N := by
  constructor
  · intro y hy
    exact Underlying.performs S (.direct a) y (.direct y hy) hN hc
  intro z y hy
  exact Underlying.performs S (.copied a z) y (.copy z y hy) hN hc

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
