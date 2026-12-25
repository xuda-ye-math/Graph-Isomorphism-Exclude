module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Run
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Numbered
public import GIMachine.Quartic.Affine.Columns.Quotient

@[expose] public section

/-!
# Computing the coordinates of a single ordered label

The ambient representation and the quotient use the same field. The
prime-field structure inherited from the tensor product is used only
for the internal rank tests and the conversion between the two systems of coordinates.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open GI.FiniteAlgebra (SplitColumns)
open scoped Classical

attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} [∀ i, Nontrivial (M i).V] (h : Layers Γ u x C)
    {r : ∀ i, Fin (C i).lineRows.length} (hr : Num Γ (fun i => (r i).val))

abbrev spaceAt (C : ∀ i, (M i).Chief) (r : ∀ i, Fin (C i).lineRows.length) (i : α) :=
  (C i).indexedFamily.W ((C i).solverLabel (r i))

abbrev labelSplit (C : ∀ i, (M i).Chief) (r : ∀ i, Fin (C i).lineRows.length) (i : α) :=
  (C i).columns ((C i).solverLabel (r i))

include h hr

theorem blockMatrix :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis (labelSplit C r i).block) := by
  apply Word.congr (h.diagonalMatrix (r := r) hr)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    (congrArg (LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis)
      ((C i).solver_block (r i)).symm)

theorem columnChart :
    ScalarChart Γ (fun i => (C i).scalarBasis)
      (fun i => Columns.restrict (C i).scalarBasis (labelSplit C r i).coords)
      (fun i => (labelSplit C r i).quotientBasis) := by
  exact Columns.quotient (C := labelSplit C r) (h.data.scalarBasis C) h.fourthLength
    (h.blockMatrix (r := r) hr)

theorem labelDimension : Num Γ (fun i => (labelSplit C r i).size) :=
  (h.columnChart (r := r) hr).size

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
