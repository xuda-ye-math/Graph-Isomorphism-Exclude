module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Augment

@[expose] public section

/-!
# From the displayed radical layer to the augmented module

The computed section supplies the two actions. The coefficient
algebra retains its original inclusion into the residue ring.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

abbrev totalModule {F M : Type} [Field F] [Ring M] [Algebra F M]
    (L : Layer F M) : Module F (↥L.base × L.V) := inferInstance

scoped instance layerModule {F M : Type} [Field F] [Ring M] [Algebra F M]
    (L : Layer F M) : Module F (↥L.base × L.V) := totalModule L

theorem augments {F M : Type} [Field F] [Ring M] [Algebra F M]
    {L : Layer F M} (s : L.Section) : Augments s.actions s.augmented :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}

abbrev LayerView (Γ : Formula.Context α)
    (s : ∀ i, (L i).Section)
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i).base)
    (v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (L i).V)
    (w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W (M i))) : Prop :=
  Bimodule (R := fun i => W (M i)) (V := fun i => (L i).V)
    (C := fun i => (L i).base) Γ (fun i => (s i).actions) c v w

namespace LayerView

variable
    {s : ∀ i, (L i).Section}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i).base}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (L i).V}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W (M i))}
    (h : LayerView Γ s c v w)
include h

theorem augmented : Seen (C := fun i => (L i).base) (W := fun i => W (M i))
    Γ (fun i => (s i).augmented) (fun i => productBasis (c i) (v i)) c w :=
  Bimodule.augmented h (fun i => (s i).augmented) (fun i => augments (s i))

end LayerView

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
