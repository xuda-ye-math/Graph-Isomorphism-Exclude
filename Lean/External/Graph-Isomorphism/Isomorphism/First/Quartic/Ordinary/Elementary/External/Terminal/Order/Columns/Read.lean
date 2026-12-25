module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Chart
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Diagonal.Power
public import GIMachine.Quartic.Affine.Columns.Action

@[expose] public section

/-!
# Reading the projected fourth power in the installed quotient basis

First evaluate the ambient fourth power in the original coordinates.
Each requested quotient coefficient is obtained from the corresponding
diagonal projector by a single basis conversion. The same conversion
applies to a compressed endomorphism, including one specified up to a
nonzero scalar.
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

include h hr

theorem powerCoordinate {v : ∀ i, (M i).V}
    (hv : Word Γ (fun i => Elimination.row (M i).coords.tests (v i)))
    {j : ∀ i, Fin (labelSplit C r i).size} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row
      (GI.FiniteAlgebra.Coordinates.fromBasis (C i).scalarBasis).tests
      ((labelSplit C r i).quotientBasis.repr
        ((C i).indexedFamily.q ((C i).solverLabel (r i))
          ((M i).powerOver (M i).powerBase.K (v i))) (j i))) := by
  have a : Columns.Vector Γ (fun i => (C i).scalarBasis) (fun i => (M i).ambientFourthBasis)
      (fun i => (M i).fourthRows) (fun i => (M i).power (v i)) := by
    intro β Δ e inc b hb
    exact (h.weaken inc).powerEntry (v := fun z => v (e z)) (hv.weaken inc) (a := b) hb
  apply (Columns.coordinate (labelSplit C r) (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (h.blockMatrix (r := r) hr) (h.columnChart (r := r) hr)
    (z := fun i => (M i).power (v i)) a (i := j) hj).congr
  intro i
  exact congrArg (fun w =>
    Elimination.row (GI.FiniteAlgebra.Coordinates.fromBasis (C i).scalarBasis).tests
      ((labelSplit C r i).quotientBasis.repr
        ((C i).indexedFamily.q ((C i).solverLabel (r i)) w) (j i)))
    ((M i).fourthExtension_power (v i))

theorem compressedCoordinate {T : ∀ i, Module.End (M i).powerBase.K (M i).Fourth}
    (ht : Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis (T i)))
    {a b : ∀ i, Fin (labelSplit C r i).size}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Elimination.row
      (GI.FiniteAlgebra.Coordinates.fromBasis (C i).scalarBasis).tests
      ((labelSplit C r i).quotientBasis.repr
        ((labelSplit C r i).q (T i ((labelSplit C r i).inc
          ((labelSplit C r i).quotientBasis (b i))))) (a i))) :=
  Columns.compressed (labelSplit C r) (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) (h.blockMatrix (r := r) hr) (h.columnChart (r := r) hr)
    (T := T) ht (r := a) (s := b) ha hb

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
