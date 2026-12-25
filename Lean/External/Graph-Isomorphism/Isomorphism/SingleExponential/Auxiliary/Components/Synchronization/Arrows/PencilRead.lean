module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilSend
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilRequest
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleRead

@[expose] public section

/-!
# Reading the same-alphabet pencil request

The displayed unital rule supplies the full pair packet, using
the retained alphabet and the subgroup's original generator order.
All row counts come from the displayed data.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

theorem pencilRead : PencilProgram.Renders pencilProgram := by
  intro α Γ p prime G X W group dec alphabet decX ring algebra finite
    q d A c N k T l τ fix hl hk bound B v f hd hg ht
  have u := Pencil.of_visible (q := q) (A := A) (B := B) v
  exact (u.target f hk l fix hl hg τ ht).read

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
