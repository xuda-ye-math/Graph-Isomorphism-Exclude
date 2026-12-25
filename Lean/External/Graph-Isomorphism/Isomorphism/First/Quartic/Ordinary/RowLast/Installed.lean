module

public import Isomorphism.Enumeration.Graph
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Quartic.Ordinary.RowLast.Compile

@[expose] public section

/-!
# One late initializer, hence all three comparisons

The frame invariant and the layer certificate are proved at each
visited site. No row data or correctness certificate for the input
coset is supplied separately. The common table executor is the only
program still passed to this construction.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Quartic.Model.Installed (clipped localPlan)
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular GI.Quartic.Large.Linear
open GI.Quartic.OrdinaryRAM.Regular.Comparison

variable (main : GI.CFSG.Factors)

open GI.RAM.First.Quartic.Inflation.Solvable (solver)

private theorem tariff_late (t : Raised.Plan) (k : ℕ) (find w : Bound.Monomial)
    (r : Tables.Rates) (c : ℕ → Bound.Monomial) (d : ℕ) (layer : Routine) :
    Last.price (plan (Components.tariff t k find w r c d) k) layer =
      Last.price (plan (Components.tariff t k find w r c 0) k) layer := rfl

private theorem tariff_power (t : Raised.Plan) (k : ℕ) (find w : Bound.Monomial)
    (r : Tables.Rates) (c : ℕ → Bound.Monomial) (d : ℕ) :
    Invocation.rowExitPower (plan (Components.tariff t k find w r c 0) k) =
      Invocation.rowExitPower (plan (Components.tariff t k find w r c d) k) := rfl

theorem late_ready
    (compute : TableRAM.EnumerationComputes (fun _ hd => Matching.tables base.rates hd main.aut) Timing.work) :
    ∃ r : Routine, LateReady main r := by
  obtain ⟨r,hr⟩ := Last.compile compute GI.Enumeration.Table.reserve (Engine.traversal solver)
    (Invocation.rowExitPower (plan (localPlan base 0 0 0) 0))
    (Last.price_poly (plan (localPlan base 0 0 0) 0) (layerRoutine main))
  refine ⟨r,?_⟩
  intro d hd a N hN y hy
  have hp := clipped base 0 main 0 d hd a y hy
  have hv := layer_ready main (layerOnly main) a N hN y hy
  have power := tariff_power base 0 GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work 0) (Model.Installed.rates 0) (Model.Installed.calls 0) d
  have price := tariff_late base 0 GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work 0) (Model.Installed.rates 0) (Model.Installed.calls 0) d
    (layerRoutine main)
  constructor
  · intro w hw
    let u := Entry.base (a.site y) hp w true
    let v : Last.Visit (plan (localPlan base 0 0 d) 0) :=
      ⟨d,hd,_,0,installedAt main d hd,a,y,Late.direct (a.site y) w,u.positive,u.pointwise⟩
    apply hr _ v (layerRoutine main) N rfl power _ hN
    · rw [← price]
      exact v.price_bound (layer := layerRoutine main) hN (a.comparisonInput y hN hv _ hw)
    exact ⟨⟨plan (localPlan base 0 0 d) 0,v⟩,rfl,rfl⟩
  intro z w hw
  let u := Entry.copy (a.site y) hp z w
  let v : Last.Visit (plan (localPlan base 0 0 d) 0) :=
    ⟨d,hd,_,0,installedAt main d hd,a,y,Late.copy (a.site y) z w,u.positive,u.pointwise⟩
  apply hr _ v (layerRoutine main) N rfl power _ hN
  · rw [← price]
    exact v.price_bound (layer := layerRoutine main) hN (a.comparisonInput y hN hv _ hw)
  exact ⟨⟨plan (localPlan base 0 0 d) 0,v⟩,rfl,rfl⟩

theorem initializers
    (compute : TableRAM.EnumerationComputes (fun _ hd => Matching.tables base.rates hd main.aut) Timing.work) :
    InitializersExist main := by
  obtain ⟨r,h⟩ := late_ready main compute
  exact starts_of_ready main compute r h

end GI.Quartic.Model.Reduced.Installed


