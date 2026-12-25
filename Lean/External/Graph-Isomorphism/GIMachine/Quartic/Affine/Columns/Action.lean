module

public import GIMachine.Quartic.Affine.Columns.Section
public import GIMachine.Quartic.Affine.Scalars.Entry

@[expose] public section

/-!
# Computing the projected vector and a compressed matrix entry

For a vector z, measure the ambient vector P z, where P = s q.
For a matrix T, first read a column of the quotient basis through s,
apply T and measure its projection in exactly the same way. This
returns the matrix of q T s even when T moves the summand.
-/

noncomputable section

namespace GI.RAM.Quartic.Columns

open Formula Module GI.FiniteAlgebra Elimination Spectral
open GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α}
    {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {W : α → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (K i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (W i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {U R : α → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module (K i) (U i)]
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (C : ∀ i, SplitColumns (K i) (U i) (W i) (R i))
    (v : Nonunit.Visible Γ b)
    (n : Num Γ (fun i => (C i).order.length))

variable (ord : ∀ i, Listing (C i).order)
    (hp : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (C i).block))

include v n ord hp

theorem projection {z : ∀ i, U i}
    (hz : Vector Γ b (fun i => (C i).basis) (fun i => (C i).order) z) :
    Word Γ (fun i => row (restrict (b i) (C i).coords).tests ((C i).q (z i))) :=
  sectionRow C v n (w := fun i => (C i).q (z i))
    (Vector.transform (a := fun i => (C i).basis) (z := z) (T := fun i => (C i).block)
      v n ord hz hp)

variable (chart : ScalarChart Γ b (fun i => restrict (b i) (C i).coords)
    (fun i => (C i).quotientBasis))

include chart

theorem coordinate {z : ∀ i, U i}
    (hz : Vector Γ b (fun i => (C i).basis) (fun i => (C i).order) z)
    {i : ∀ a, Fin (C a).size} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests
      ((C a).quotientBasis.repr ((C a).q (z a)) (i a))) :=
  chart.coefficient (v := fun a => (C a).q (z a))
    (projection C v n ord hp (z := z) hz) (r := i) hi

theorem compressed {T : ∀ i, End (K i) (U i)}
    (ht : Spectral.Table Γ b (fun i => (C i).order)
      (fun i => LinearMap.toMatrixAlgEquiv (C i).basis (T i)))
    {r s : ∀ i, Fin (C i).size} (hr : Num Γ (fun i => (r i).val))
    (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      ((C i).quotientBasis.repr
        ((C i).q (T i ((C i).inc ((C i).quotientBasis (s i))))) (r i))) := by
  let w := fun i => (C i).quotientBasis (s i)
  let z := fun i => (C i).inc (w i)
  apply coordinate C v n ord hp chart (z := fun i => T i (z i)) _ (i := r) hr
  exact Vector.transform (a := fun i => (C i).basis) (z := z) (T := T) v n ord
    (sectionVector C v (w := w) (chart.vector (r := s) hs)) ht

end GI.RAM.Quartic.Columns
