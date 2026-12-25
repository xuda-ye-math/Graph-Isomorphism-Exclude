module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Visible
public import Isomorphism.First.Enumeration.Paid
public import Isomorphism.First.Quartic.First.Linear.Engine.Replay
public import Isomorphism.First.Quartic.Ordinary.RowSource.Entry
public import Isomorphism.First.Quartic.Ordinary.Residual.Funded

@[expose] public section

/-!
# A graph machine with visible ordinary visits

The entry conversion reconstructs the numbered top action using the
visible owner map. Later invocations transmit that action explicitly.
The ordinary replay and projection program are both chosen before the
input graphs and their maximum degree. They share one register reserve.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Paid

open GI.Bound GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation
open GI.Enumeration.Exact.Funding (Actions Capped)
open GI.Quartic.OrdinaryRAM (Sources Components)
open GI.Quartic.OrdinaryRAM.Components (tariff Implements concrete)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial)
    (r : Tables.Rates) (main : GI.CFSG.Factors)
    (c : ℕ → Monomial) (get : Sources (tariff base k find w r c) k)
    (capped : Capped b c) (solve : Solvable.Solver)

abbrev handlers : Actions base k find w r c :=
  OrdinaryRAM.actions get

variable (B : Components)
    (ok : Implements base k find w r c main get B (Large.Linear.Engine.traversal solve)
      GI.Enumeration.Table.reserve)

/-- One physical chronological replay for the two possible frame entries. -/
def replay : Large.Entry.Replay GI.Enumeration.Table.reserve
    (GI.Enumeration.Paid.solvers base k find w b r main c (handlers base k find w r c get)) :=
  let W := Large.Linear.Engine.traversal solve
  let K := concrete base k B W GI.Enumeration.Table.reserve
  Large.Linear.Engine.replay solve (GI.Enumeration.Paid.operation base k find w b r)
    (K.visibleResidual base k find w b r main c (handlers base k find w r c get)
      GI.Enumeration.Table.reserve (OrdinaryRAM.Regular.Layers.prepare GI.Enumeration.Table.reserve)
      (Components.funded base k find w r c main get B W GI.Enumeration.Table.reserve ok))

/-- The graph interface fixes the register reserve globally. -/
def intersections : GI.Enumeration.Table.Intersections GI.Enumeration.Table.reserve :=
  GI.Enumeration.Paid.intersections base k find w b r main c (handlers base k find w r c get)
    capped (replay base k find w b r main c get solve B ok)

end GI.Quartic.Model.Reduced.Paid
