module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Current
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Static

@[expose] public section

/-!
# Reading the initial refinement state at a higher layer

The original permutation order determines both sections and the
common list of matrices. Only the stored record and the current
level are needed in the physical context.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.Residue GI.Auxiliary.Radical GI.Auxiliary.SingleExponential.Linearization
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open LinearizationRAM GI.Auxiliary.SingleExponential.Refinement
open RefinementRAM HistoryRAM.LinearizationRAMLayer

namespace AtRecord

variable {α : Type} {Γ : Formula.Context α} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Forest.Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r) {j : α → ℕ} (hj : Num Γ j)
include h hj

theorem layerCurrent (good : ∀ i, (t i).equation.claim (r i) (j i+1))
    (clear : ∀ i, (t i).equation.Clear (r i) (j i)) :
    Initial (G := fun i => (w i).x.K) (L := fun i => (t i).equation.stage (r i) (j i))
    (E := fun i => (t i).firstOnLabels (r i)) (B := fun i => (t i).secondOnLabels (r i))
    (z := fun i => (t i).equation.targetUnit (r i))
    (fun i => (t i).equation.sectionAt (r i) (j i))
    (fun i => (t i).equation.baseBasis (r i) (j i)) (fun i => (t i).equation.layerBasis (r i) (j i))
    (fun i => (t i).equation.residueBasis (r i))
    (fun i => (w i).x.localList) (fun i => (t i).motion (r i) (j i) (good i))
    (fun i => (t i).equation.shiftAt (r i) (j i))
    (fun i => @HistoryRAM.Equation.shifted (t i).equation (r i) (j i) (clear i))
    (fun i => (t i).equation.adjusted (r i) (j i) (good i)) clear
    (fun i => (t i).equation.layerOrigin (r i) (j i) (good i)
      ((t i).firstOnLabels (r i)) ((t i).secondOnLabels (r i)) rfl rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun i => (t i).equation.aligned (r i) (j i) (good i)
      ((t i).firstOnLabels (r i)) ((t i).secondOnLabels (r i)) rfl rfl)
    (fun i => (t i).layer_valid (r i) (j i) (good i)) Γ :=
  h.recordView.layerCurrent hj good clear
    (fun i => (t i).motion (r i) (j i) (good i)) (fun i => (w i).x.localList)
    (fun i => (t i).selected) (fun i => (t i).listed_left.symm)
    (fun i => (t i).listed_right.symm) (fun _ _ => rfl)
    (fun i => (t i).firstOnLabels (r i)) (fun i => (t i).secondOnLabels (r i))
    (fun _ => rfl) (fun _ => rfl) (fun i => (t i).layer_valid (r i) (j i) (good i))

end AtRecord

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
