module

public import Isomorphism.Enumeration.Chief.Columns.Reader
public import Isomorphism.Enumeration.Chief.Rows.Projector
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Split

@[expose] public section

/-!
# Computing the joint column coordinates

For every row use the section induced by its explicit tensor projector.
The matrix measured by the ambient routine is exactly its block.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.FiniteAlgebra (SplitColumns)
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

include h in
theorem jointColumns (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.Enumeration.workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors)
    (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val)) :
    ∃ coords, JointColumns Γ u x C main r coords := by
  let s := fun i => (C i).rowSplit (main i) (r i)
  let coords := fun i => Columns.restrict (C i).scalarBasis (s i).columns.coords
  refine ⟨coords,⟨h⟩,s,?_,rfl⟩
  apply Word.congr (h.rowProject hd nd hw main r hr)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    (congrArg (LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis)
      ((C i).rowSplit_block (main i) (r i)).symm)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
