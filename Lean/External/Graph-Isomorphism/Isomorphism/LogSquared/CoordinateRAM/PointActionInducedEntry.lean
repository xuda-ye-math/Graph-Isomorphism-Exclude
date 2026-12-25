module

public import GIMachine.Quartic.Affine.Columns.Action
public import GIMachine.Quartic.Affine.Columns.Quotient

@[expose] public section

/-! # Recover an induced matrix from any compatible lift through the measured section -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace OldTape
open Module GI.RAM.Quartic GI.FiniteAlgebra GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates.Decompose GI.Vector.Coordinates.Decompose.Effective

variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (C : ∀ i, SplitColumns (K i) (U i) (W i) (R i))
    (v : Nonunit.Visible Γ b) (n : Num Γ (fun i => (C i).order.length))
    (h : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (C i).block))

include v n h in
theorem inducedEntry (ord : ∀ i, Listing (C i).order)
    (T : ∀ i, End (K i) (U i)) (A : ∀ i, End (K i) (W i))
    (ha : ∀ i x, (C i).q (T i x) = A i ((C i).q x))
    (ht : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (T i)))
    (j k : ∀ i, Fin (C i).size)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      ((C i).quotientBasis.repr (A i ((C i).quotientBasis (k i))) (j i))) := by
  apply (Columns.compressed C v n ord h (Columns.quotient C v n h)
    (T := T) ht (r := j) (s := k) hj hk).congr
  intro i
  rw [ha,(C i).same]

end OldTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
