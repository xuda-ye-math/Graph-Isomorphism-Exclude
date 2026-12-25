module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Budgeted.Installed
public import Isomorphism.Quartic.Model.Reduced.Paid

@[expose] public section

/-!
# Installed graph execution with the visible ordinary wire

The seed is fixed. It contributes no procedure or variable exponent.
The visible ordinary entry reconstructs the top action before starting
the loop, and every subsequent frame carries its own top action.
The remaining routine obligations concern this particular wire and
this particular family of semantic replies.
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.Bound GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation
open GI.Vector.Homogeneous
open GI.Quartic.Model.Installed (work bound rates calls sources)
open GI.Quartic.OrdinaryRAM (Components)

def base : Frame.Raised.Plan :=
  let u : Monomial := ⟨0,0⟩
  ⟨0,GI.Enumeration.Table.zeroRates,0,u,u,0,⟨⟨u,u,u⟩,u,u,0⟩⟩

abbrev scope := GI.Enumeration.Paid.rules base 0 Relative.corePrice
  (work 0) (bound 0) (rates 0)

abbrev index := scope.index

variable (main : GI.CFSG.Factors) (solve : Solvable.Solver)

abbrev Ready {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime] (B : Components) :=
  Components.Implements base 0 Relative.corePrice (work 0) (rates 0)
    (calls 0) main (sources base 0 main 0) B (Large.Linear.Engine.traversal solve)
    GI.Enumeration.Table.reserve

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable (B : Components) (ok : Ready main solve B)

def intersections : GI.Enumeration.Table.Intersections GI.Enumeration.Table.reserve :=
  Paid.intersections base 0 Relative.corePrice (work 0) (bound 0) (rates 0)
    main (calls 0) (sources base 0 main 0) (Frame.Enumeration.Model.capped 0)
    solve B ok

end GI.Quartic.Model.Reduced.Installed
