module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionExpansion

@[expose] public section

/-! # Evaluate by native matrix units when the change of basis is known only projectively -/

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

theorem viaUnits {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] j, W i j))
    (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (l : ∀ i, List (X i)) (hl : ∀ i, Listing (l i)) (hs : Num Γ (fun i => (l i).length))
    (ht : UnitEntries (productBasis B e) d Γ b) (hf : Factors M B g e Γ b l)
    (v : ∀ i, ⨂[K i] j, W i j)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (d i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (d i) ((M i).operator (g i) (v i))) := by
  let T := fun i => ((M i).operator (g i)).toLinearMap
  have hT : Coefficients (productBasis B e) Γ b T := by
    intro β Δ u inc r hr s ht
    exact numbered (fun i => M (u i)) (fun i => B (u i)) (fun i => g (u i))
      (fun i => e (u i)) (h.weaken inc) (fun i => l (u i)) (fun i => hl (u i))
      (hs.weaken inc) r s (hf inc r hr s ht)
  exact linear d T h hm (expand _ d T h hn ht hT) v hv

open GI.Vector.Coordinates.Decompose

theorem localUnits {F I : Type} [Field F] [Fintype I]
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {w : I → ℕ} (b : ∀ i, Basis (Fin (w i)) F (V i))
    {m : ℕ} (j : (∀ i, Fin (w i)) ≃ Fin m) (r s : Fin m) :
    Units.matrix ((Basis.piTensorProduct b).reindex j) r s =
      PiTensorProduct.map (fun i => Units.matrix (b i) (j.symm r i) (j.symm s i)) := by
  classical
  rw [Units.tensor_matrix]
  apply LinearMap.ext
  intro v
  simp only [Units.matrix,LinearMap.smulRight_apply,Basis.coord_apply,
    Basis.repr_reindex_apply,Basis.reindex_apply]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
