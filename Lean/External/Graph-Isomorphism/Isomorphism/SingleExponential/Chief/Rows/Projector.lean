module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Rows.Projector
public import Isomorphism.SingleExponential.Chief.Rows.Factors
public import Isomorphism.SingleExponential.Chief.Rows.Label

@[expose] public section

/-!
# Computing the complete row projector

Both products follow the lists used in the ordered chart. Successive
multiplication starts at the identity, also covering an empty list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h nd hw

variable (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val))

include hr

theorem rowActiveAt (a : ∀ i, (C i).activeSlots)
    (ha : Spectral.At Γ (fun i => (C i).activeRows) a) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis
        ((C i).rowActive (main i) (r i) (a i))) := by
  apply h.rowTensor main r a
  intro k
  let l := fun i => ((C i).atRow (main i) (r i)).simpleLabel (a i) k
  exact h.nativeTable (fun i => (C i).activeProject (main i) (a i) (l i))
    (h.activeProjectAt a ha nd main l (h.jointLabelAt nd hw main r hr a ha k))

theorem activeProductAt :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => ((C i).activeRows.map fun a =>
        LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis
          ((C i).rowActive (main i) (r i) a)).prod) := by
  let k := fun i => (C i).activeRows.length
  have factors := (h.liftFin k).rowActiveAt (nd.liftFin k) (hw.liftFin k)
    (fun z => main z.1) (fun z => r z.1) (hr.liftFin k)
    (fun z => (C z.1).activeRows.get z.2) ⟨Sigma.snd,Num.finIndex Γ k,fun _ => rfl⟩
  exact Spectral.Table.product (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (fun i => (C i).activeRows)
    (fun i a => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis
      ((C i).rowActive (main i) (r i) a)) h.activeLength factors

theorem rowProjectAt :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis
        ((C i).rowProject (main i) (r i))) := by
  apply Word.congr (Spectral.Table.mul (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (h.activeProductAt nd hw main r hr)
    (h.lineProductAt nd hw main r hr))
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    ((C i).rowProject_matrix (main i) (r i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
