module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Branch
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Leaf

@[expose] public section

/-!
# The two concrete outcomes of the homogeneous service

Only a cyclic core can start a terminal transcript. Every other
outcome calls the split action on the primitive system returned by
the same core walk. Charging the search does not alter either trace.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

open GI.Bound
open GI.Vector.Homogeneous

abbrev CoreData (y : VectorJob R t e) :=
  Σ C : Split.Cyclic y.problem.top.ker d y.dim, y.problem.LiftList C

abbrev endAt (a : Invocation U) (term : Prepared.Terminal a.R t e)
    (y : VectorJob a.R t e) (s : CoreData y) : End a y :=
  term y.frame y.problem s.1 s.2 y.bounded y.roots y.reached y.pair

def Ends (a : Invocation U) (term : Prepared.Terminal a.R t e)
    (ok : Regular.Layers.Source → Prop) : Prop :=
  ∀ (y : VectorJob a.R t e) (s : CoreData y), y.problem.findCore = .inl s →
    GI.Vector.Source.Sourced y.frame.action (vectorSize t a.j) →
    ok (terminalSource a y (endAt a term y s).body)

theorem serves (a : Invocation U) {q : Rules}
    (grants : Reserve.Grants t Relative.corePrice q a.j)
    (term : Prepared.Terminal a.R t e)
    (act : @a.I.vector = @Prepared.homogeneous _ _ _ _ _ _ _ _ _ U.S U.h.paths
      grants (Prepared.algorithm hd) term)
    {ok : Regular.Layers.Source → Prop} (single : Ends a term ok) (many : Splits a ok) :
    Serves a ok := by
  intro z hz c src
  rw [act]
  dsimp only [Port.action,Prepared.homogeneous,Prepared.service,Prepared.algorithm]
  apply charged
  cases test : c.job.problem.findCore with
  | inl s => exact leaf_captures a c (endAt a term c.job s) (single c.job s test src)
  | inr r => exact many z hz c r test

end GI.Quartic.Large.Linear.Jobs.VectorRAM
