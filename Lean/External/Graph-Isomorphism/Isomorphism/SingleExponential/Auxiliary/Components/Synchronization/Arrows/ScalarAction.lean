module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Layout

@[expose] public section

/-!
# Prime matrices for multiplication by center scalars

The scalar action on a child is left multiplication in the corner
followed by conversion back to the child basis. This yields the
linear equations imposing center-linearity of the unknown maps.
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

namespace Pencil

namespace Layout.Read

variable {α : Type} {Γ : Context α} {a : α → Layout} (h : Read Γ a)
include h

theorem scale (r : ∀ i, (a i).K) (hr : Word Γ (fun i => vector (a i).e (r i)))
    (x : ∀ i, (a i).D) (hx : Word Γ (fun i => vector (a i).d (x i))) :
    Word Γ (fun i => vector (a i).d (((a i).scalars (r i)).unop (x i))) := by
  let k := fun i => (a i).k
  refine h.pack (fun i => ((a i).scalars (r i)).unop (x i))
    (h.field.mul r (fun i => (x i).1) hr (h.head x hx)) ?_
  have rx := h.fieldMap.apply r hr
  have xv := (h.liftFin k).get (fun j => x j.1) (hx.liftFin k) Sigma.snd (Num.finIndex Γ k)
  exact (h.ambient.liftFin k).mul (fun z => (r z.1).val)
    (fun z => ((x z.1).2 z.2).val) (rx.liftFin k) xv

theorem scalarMatrix (r : ∀ i, (a i).K) (hr : Word Γ (fun i => vector (a i).e (r i))) :
    Word Γ (fun i => vector (rowEndBasis (a i).d) ((a i).scalars (r i))) := by
  let n := fun i => (a i).length
  apply h.space.pack
  apply h.space.collect
  exact (h.liftFin n).scale (fun z => r z.1) (hr.liftFin n)
    (fun z => (a z.1).d z.2) ((h.space.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

theorem scalarMap :
    Map Γ (fun i => (a i).e) (fun i => rowEndBasis (a i).d) (fun i => (a i).scalars) := by
  let n := fun i => (scalarBasis (a i).b).1
  refine ⟨h.fieldMap.source, h.space.endBasis, h.fieldMap.source.collect _ _ ?_⟩
  exact (h.liftFin n).scalarMatrix (fun z => (a z.1).e z.2)
    ((h.fieldMap.source.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Layout.Read

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
