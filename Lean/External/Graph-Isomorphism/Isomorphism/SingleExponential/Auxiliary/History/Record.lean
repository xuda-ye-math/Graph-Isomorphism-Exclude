module

public import Isomorphism.SingleExponential.Auxiliary.History.Sections
public import Isomorphism.SingleExponential.Auxiliary.Layers.Read

@[expose] public section

/-!
# Reading a balanced history at a layer test

The stored record supplies the spanning rows and translated unit.
The original regular endpoints supply the two correction kernels
and the ordered test procedure for arbitrary displayed labels.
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

open GI.Auxiliary.SingleExponential.Forest

theorem AtRecord.recordView {α : Type} {Γ : Formula.Context α} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Forest.Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r) :
    HistoryRAM.RecordView Γ (fun i => (t i).equation) r :=
  ⟨h.visible.left,h.visible.right,fun _ => rfl,h.rows.rows,h.rows.target⟩

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
