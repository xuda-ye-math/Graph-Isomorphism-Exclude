module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLinear

@[expose] public section

/-! # Run the tensor operator on the numbered product basis with the actual slot order -/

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

abbrev productBasis (i : α) := (Basis.piTensorProduct (B i)).reindex (e i)

def Factors (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (l : ∀ i, List (X i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ r : ∀ i, Fin (n (u i)), Num Δ (fun i => (r i).val) →
    ∀ s : ∀ i, Fin (n (u i)), Num Δ (fun i => (s i).val) →
    Word (Δ.bindFin fun i => (l (u i)).length) (fun z =>
      row (Coordinates.fromBasis (b (u z.1))).tests
        (factor M B g e (u z.1) (r z.1) (s z.1) ((l (u z.1)).get z.2)))

theorem run (h : Nonunit.Visible Γ b) (hn : Num Γ n) (l : ∀ i, List (X i))
    (hl : ∀ i, Listing (l i)) (hs : Num Γ (fun i => (l i).length))
    (hf : Factors M B g e Γ b l)
    (v : ∀ i, ⨂[K i] j, W i j)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (productBasis B e i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (productBasis B e i)
      ((M i).operator (g i) (v i))) := by
  refine linear (productBasis B e)
    (fun i => ((M i).operator (g i)).toLinearMap) h hn ?_ v hv
  intro β Δ u inc r hr s ht
  exact numbered (fun i => M (u i)) (fun i => B (u i)) (fun i => g (u i))
    (fun i => e (u i)) (h.weaken inc) (fun i => l (u i)) (fun i => hl (u i))
    (hs.weaken inc) r s (hf inc r hr s ht)

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
