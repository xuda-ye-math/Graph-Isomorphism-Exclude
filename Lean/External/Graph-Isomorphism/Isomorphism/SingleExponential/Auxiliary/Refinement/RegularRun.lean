module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Connect
public import Isomorphism.SingleExponential.Auxiliary.Refinement.SeedBase

@[expose] public section

/-!
# A complete first-layer test from the component procedure
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

open Reduction HistoryRAM

section

variable {w : Site} (t : w.Prepared) (r : t.Ready)

def regularSeed : Seed t.equation r w.x.K :=
  t.equation.baseSeed r (t.firstOnLabels r) (t.secondOnLabels r) (t.equation.leftImage r)
    (t.equation.rightImage r) t.route.cut.relabel (t.first_iff r) (t.second_iff r)

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

theorem AtRecord.regularSeed (h : AtRecord f Γ w d t r) :
    Seed.Display Γ (fun i => (w i).x.localList) (fun i => (t i).regularSeed (r i)) :=
  h.recordView.baseDisplay (fun i => (w i).x.localList)
    (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
    (fun i => (t i).equation.leftImage (r i)) (fun i => (t i).equation.rightImage (r i))
    (fun i => (t i).route.cut.relabel) (fun i => (t i).first_iff (r i))
    (fun i => (t i).second_iff (r i)) h.baseStatic h.baseCurrent

namespace Reduction.Engine

variable (S : SmallTable.Solver) (hc : 2 ≤ c) (E : Engine c)

def first (w : Site) (d : Displayed w.x) (t : w.Prepared) (r : t.Ready) :
    t.equation.BaseTest r (t.Decision r c) :=
  t.evaluateSeed r (t.regularSeed r) (t.residue_keeps r) (t.residue_all r).mp d S hc E

theorem firstReport (he : E.Renders) (h : AtRecord f Γ w d t r) :
    Report f Γ w t r (fun i => E.first S hc (w i) (d i) (t i) (r i)) :=
  h.evaluateSeed (fun i => (t i).regularSeed (r i)) (fun i => (t i).residue_keeps (r i))
    (fun i => ((t i).residue_all (r i)).mp) h.regularSeed S hc he

end Reduction.Engine

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
