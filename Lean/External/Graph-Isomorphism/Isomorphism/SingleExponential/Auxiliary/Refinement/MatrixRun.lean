module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Connect
public import Isomorphism.SingleExponential.Auxiliary.Refinement.SeedHigher
public import Isomorphism.SingleExponential.Auxiliary.Layers.Obstruct

@[expose] public section

/-!
# A clean higher layer from the same component procedure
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

variable {w : Site} (t : w.Prepared) (r : t.Ready) (j : ℕ)
    (h : t.equation.claim r (j+1)) (clear : t.equation.Clear r j)

def matrixSeed : Seed t.equation r w.x.K :=
  t.equation.higherSeed r j h clear (t.motion r j h) (t.firstOnLabels r) (t.secondOnLabels r)
    rfl rfl (t.layer_valid r j h) t.route.cut.relabel (t.first_iff r) (t.second_iff r)

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}

theorem AtRecord.matrixSeed (h : AtRecord f Γ w d t r) {j : α → ℕ} (hj : Num Γ j)
    (v : ∀ i, (t i).equation.claim (r i) (j i+1))
    (u : ∀ i, (t i).equation.Clear (r i) (j i)) :
    Seed.Display Γ (fun i => (w i).x.localList)
      (fun i => (t i).matrixSeed (r i) (j i) (v i) (u i)) :=
  h.recordView.higherDisplay hj v u
    (fun i => (t i).motion (r i) (j i) (v i)) (fun i => (w i).x.localList)
    (fun i => (t i).selected) (fun i => (t i).listed_left.symm)
    (fun i => (t i).listed_right.symm) (fun _ _ => rfl)
    (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
    (fun _ => rfl) (fun _ => rfl) (fun i => (t i).layer_valid (r i) (j i) (v i))
    (fun i => (t i).route.cut.relabel) (fun i => (t i).first_iff (r i))
    (fun i => (t i).second_iff (r i))

namespace Reduction.Engine

variable (S : SmallTable.Solver) (hc : 2 ≤ c) (E : Engine c)

def higher : CleanLayer c := fun _ d t r j _ v u =>
  t.evaluateSeed r (t.matrixSeed r j v u) (t.layer_keeps r j v)
    (t.layer_all r j v).mp d S hc E

theorem higherReport (he : E.Renders) : (E.higher S hc).Renders := by
  intro α Γ f w d t r h j hj _ v u
  exact h.evaluateSeed (fun i => (t i).matrixSeed (r i) (j i) (v i) (u i))
    (fun i => (t i).layer_keeps (r i) (j i) (v i))
    (fun i => ((t i).layer_all (r i) (j i) (v i)).mp) (h.matrixSeed hj v u) S hc he

end Reduction.Engine

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
