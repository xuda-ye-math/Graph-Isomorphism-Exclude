module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionImages

@[expose] public section

/-! # Allow the cheaper of the two basis image computations -/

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

theorem viaImages {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] j, W i j))
    (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (l : ∀ i, List (X i)) (hl : ∀ i, Listing (l i)) (hs : Num Γ (fun i => (l i).length))
    (ht : Images (productBasis B e) d Γ b ∨ Images d (productBasis B e) Γ b)
    (hf : Factors M B g e Γ b l)
    (v : ∀ i, ⨂[K i] j, W i j)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (d i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (d i) ((M i).operator (g i) (v i))) := by
  rcases ht with t | t
  · exact transport M B g e d h hn hm l hl hs (ofImages _ _ h hn hm t) hf v hv
  · have j := changeBoth d (productBasis B e) h hm hn (ofImages _ _ h hm hn t)
    exact (j _).mpr (run M B g e h hn l hl hs hf v ((j v).mp hv))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
