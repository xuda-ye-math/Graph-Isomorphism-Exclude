module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionProduct

@[expose] public section

/-! # Compute a numbered tensor matrix entry from the permuted local coefficients -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] {H : α → Type} [∀ i, Group (H i)]
    {W : ∀ i, X i → Type} [∀ i j, AddCommGroup (W i j)] [∀ i j, Module (K i) (W i j)]
    {κ : ∀ i, X i → Type} (M : ∀ i, TensorMotion (K i) (W i) (H i))
    (B : ∀ i j, Basis (κ i j) (K i) (W i j)) (g : ∀ i, H i)
    {n : α → ℕ} (e : ∀ i, (∀ x, κ i x) ≃ Fin (n i))

def factor (i : α) (r s : Fin (n i)) (x : X i) : K i :=
  (M i).localMatrix (B i) (g i) x ((e i).symm r x) ((e i).symm s ((M i).π (g i) x))

theorem numbered (h : Nonunit.Visible Γ b) (l : ∀ i, List (X i))
    (hl : ∀ i, Listing (l i)) (hn : Num Γ (fun i => (l i).length))
    (r s : ∀ i, Fin (n i))
    (hf : Word (Γ.bindFin fun i => (l i).length) (fun z =>
      row (Coordinates.fromBasis (b z.1)).tests
        (factor M B g e z.1 (r z.1) (s z.1) ((l z.1).get z.2)))) :
    Word Γ (fun i =>
      let u := (Basis.piTensorProduct (B i)).reindex (e i)
      row (Coordinates.fromBasis (b i)).tests (u.repr ((M i).operator (g i) (u (s i))) (r i))) := by
  apply (fieldProduct h l hl hn (fun i => factor M B g e i (r i) (s i)) hf).congr
  intro i
  exact congrArg (row (Coordinates.fromBasis (b i)).tests)
    ((M i).numberedEntry_eq (B i) (g i) (e i) (r i) (s i)).symm

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
