module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionConjugatePort

@[expose] public section

/-! # Interpret a measured matrix in its given basis -/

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

variable {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {n : α → ℕ} (d : ∀ i, Basis (Fin (n i)) (K i) (V i))
    (T : ∀ i, End (K i) (V i))

theorem fromTable
    (a : ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
      ∀ r s : ∀ i, Fin (n (u i)), Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
      Word Δ (fun i => row (Coordinates.fromBasis (b (u i))).tests
        (LinearMap.toMatrixAlgEquiv (d (u i)) (T (u i)) (r i) (s i)))) :
    Coefficients d Γ b T := by
  intro β Δ u inc r hr s hs
  apply (a inc r s hr hs).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
