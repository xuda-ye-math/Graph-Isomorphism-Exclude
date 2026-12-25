module

public import Isomorphism.Enumeration.Graph
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Variable
public import Isomorphism.Quartic.Model.Reduced.Independent

@[expose] public section

/-!
# Installing the first initializer at all graph degrees

Only the allowance for auxiliary calls varies in the local tariff.
It does not occur in the bound for this program. This uniformity
allows us to choose the program and both constants in its fee before
choosing the maximum degree.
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

private theorem tariff_price (t : Raised.Plan) (k : ℕ) (find w : Bound.Monomial)
    (r : Tables.Rates) (c : ℕ → Bound.Monomial) (d : ℕ) (layer : Routine) :
    Initial.price (plan (Components.tariff t k find w r c d) k) layer =
      Initial.price (plan (Components.tariff t k find w r c 0) k) layer := rfl

/-- The other controller entries are irrelevant to the layer specification. -/
def layerOnly : Routines :=
  let u := layerRoutine main
  ⟨u,u,u,fun _ => u.code,0,0⟩

def FirstReady (r : Routine) : Prop :=
  ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y → ∀ w, Frame.Remaining.rows w ∈ (a.site y).path →
      Start (Early.plan (a.site y) w) r GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N

theorem first_ready
    (compute : TableRAM.EnumerationComputes (fun _ hd => Matching.tables base.rates hd main.aut) Timing.work) :
    ∃ r : Routine, FirstReady main r := by
  obtain ⟨r,hr⟩ := Initial.compile (Initial.Sample.replay compute) GI.Enumeration.Table.reserve
    (Initial.price_poly (plan (localPlan base 0 0 0) 0) (layerRoutine main))
  refine ⟨r,?_⟩
  intro d hd a N hN y hy w hw
  have hp := clipped base 0 main 0 d hd a y hy
  have hv := layer_ready main (layerOnly main) a N hN y hy
  apply hr (Early.plan (a.site y) w) _ N
  · let v : Initial.Visit (plan (localPlan base 0 0 d) 0) :=
      ⟨d,hd,_,0,installedAt main d hd,a,y,hp,w⟩
    exact ⟨⟨plan (localPlan base 0 0 d) 0,v⟩,rfl,rfl⟩
  · rfl
  · exact (by decide : 1 ≤ 2).trans (a.two hN)
  rw [← tariff_price base 0 GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work 0) (Model.Installed.rates 0) (Model.Installed.calls 0) d]
  exact a.comparisonPrice y hN hv w hw

end GI.Quartic.Model.Reduced.Installed

