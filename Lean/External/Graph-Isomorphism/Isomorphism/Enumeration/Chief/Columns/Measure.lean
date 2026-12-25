module

public import Isomorphism.Enumeration.Chief.Columns.Reader

@[expose] public section

/-!
# Measuring projected matrices

The matrix on the quotient is independent of the section used to lift
a basis vector. Every column is computed using the measured projector.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.FiniteAlgebra (SplitColumns)
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1200000

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief}
    [∀ i, Nontrivial (M i).V]



namespace JointColumns

variable {main : ∀ _ : α, GI.CFSG.Factors}
    {r : ∀ i, Fin ((C i).jointRows (main i)).length}
    {coords : ∀ i, GI.FiniteAlgebra.Coordinates (ZMod (p i)) (jointSpace C main r i)}
    (w : JointColumns Γ u x C main r coords)

include w

theorem matrices (T : ∀ i, Module.End (M i).powerBase.K (M i).Fourth)
    (ht : Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (M i).ambientFourthBasis (T i)))
    (A : ∀ i, jointSpace C main r i ≃ₗ[(M i).powerBase.K] jointSpace C main r i)
    (hA : ∀ i y, (jointSplit C main r i).q (T i y) = A i ((jointSplit C main r i).q y))
    {a b : ∀ i, Fin (jointSplit C main r i).size}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Elimination.row
      (GI.FiniteAlgebra.Coordinates.fromBasis (C i).scalarBasis).tests
      ((jointSplit C main r i).quotientBasis.repr
        (A i ((jointSplit C main r i).quotientBasis (b i))) (a i))) := by
  have hv := w.chart
  obtain ⟨⟨h⟩,s,hs,rfl⟩ := w
  apply (Columns.compressed (fun i => (s i).columns) (h.data.scalarBasis C) h.fourthLength
    (fun i => (M i).fourthRows_spec) hs hv (T := T) ht (r := a) (s := b) ha hb).congr
  intro i
  let v := (s i).columns.quotientBasis (b i)
  have e := (hA i ((s i).columns.inc v)).trans (congrArg (A i) ((s i).columns.same v))
  exact congrArg (fun y =>
    Elimination.row (GI.FiniteAlgebra.Coordinates.fromBasis (C i).scalarBasis).tests
      ((s i).columns.quotientBasis.repr y (a i))) e

end JointColumns
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
