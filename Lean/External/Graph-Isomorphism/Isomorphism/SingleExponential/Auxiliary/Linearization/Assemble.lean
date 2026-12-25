module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Layer

@[expose] public section

/-!
# Assembling an augmented layer from its individual action matrices

Each coefficient basis vector supplies a pair of matrices.
Packing these matrices gives the input for the general computation
of right-linear forms.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

section

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {R V : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (R i)}
    {E : ∀ i, Actions (ZMod (p i)) (C i) (C i) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (R i)}

theorem assemble (ring : Nonunit.Visible Γ w)
    (incl : Map Γ c w (fun i => (C i).val.toLinearMap)) (layer : Shown Γ v)
    (left : Map (Γ.bindFin m) (fun z => v z.1) (fun z => v z.1)
      (fun z => (E z.1).left (c z.1 z.2)))
    (right : Map (Γ.bindFin m) (fun z => v z.1) (fun z => v z.1)
      (fun z => (E z.1).post (c z.1 z.2))) :
    Bimodule Γ E c v w :=
  ⟨ring,incl,layer,
    ⟨incl.source,layer.linear layer,incl.source.collect _ _ left.packed⟩,
    ⟨incl.source,layer.linear layer,incl.source.collect _ _ right.packed⟩⟩

end

section

variable {γ ζ : Type} {Ξ : Formula.Context γ} {Ω : Formula.Context ζ}
    {p n m l : γ → ℕ} [∀ i, Fact (p i).Prime]
    {M : γ → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}

abbrev LayerDisplay (Ξ : Formula.Context γ)
    (s : ∀ i, (L i).Section)
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i).base)
    (v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (L i).V)
    (w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W (M i))) :=
  Seen (C := fun i => (L i).base) (W := fun i => W (M i))
    Ξ (fun i => (s i).augmented) (fun i => productBasis (c i) (v i)) c w

end

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
