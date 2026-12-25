module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Record
public import Isomorphism.SingleExponential.Auxiliary.Refinement.View
public import GIReduce.Auxiliary.SingleExponential.Linearization.Setup

@[expose] public section

/-!
# Displaying the fixed part of a matrix comparison

The image bases preserve the order of the original rows. Thus
their inclusions cost just the displayed embedding matrices.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open RefinementRAM

namespace Seen

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {W U : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (W i)}
    {A : ∀ i, Augmented (C i) (U i)}
    {u : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    (h : Seen Γ A u c w)
include h

theorem coefficients : Map Γ (fun i => ((A i).coefficients (c i)).2)
    (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2)
    (fun i => (A i).coeff.range.val.toLinearMap) := by
  refine ⟨⟨h.ring.prime,h.inclusion.source.size⟩,h.space,h.coeff.images.congr ?_⟩
  intro i
  rw [columns_eq,columns_eq]
  apply congrArg (BasisRAM.matrix ((A i).matrixBasis (u i) (c i) (w i)).2)
  apply List.map_congr_left
  intro j _
  exact ((A i).coefficients_apply (c i) j).symm

variable [∀ i, IsSemisimpleRing (C i)]

theorem vectors : Map Γ (fun i => ((A i).vectors (u i)).2)
    (fun i => ((A i).matrixBasis (u i) (c i) (w i)).2)
    (fun i => (A i).embed.range.subtype) := by
  refine ⟨⟨h.ring.prime,h.proj.source.size⟩,h.space,h.embed.images.congr ?_⟩
  intro i
  rw [columns_eq,columns_eq]
  apply congrArg (BasisRAM.matrix ((A i).matrixBasis (u i) (c i) (w i)).2)
  apply List.map_congr_left
  intro j _
  exact ((A i).vectors_apply (u i) j).symm

theorem static (x : ∀ i, U i) (hx : Word Γ (fun i => vector (u i) (x i))) :
    Static Γ (fun i => (A i).ground (u i) (c i) (w i) (x i)) :=
  ⟨h.ambient,h.ring,h.vectors,h.read,h.embedAt x hx⟩

end Seen

namespace Bimodule

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {R V : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (R i)}

variable
    {E : ∀ i, Actions (ZMod (p i)) (C i) (C i) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (R i)}
    (h : Bimodule Γ E c v w)
include h

theorem pair (x : ∀ i, V i) (hx : Word Γ (fun i => vector (v i) (x i))) :
    Word Γ (fun i => vector (productBasis (c i) (v i)) (1,x i)) :=
  Product.pair (a := c) (b := v) (x := fun _ => 1) (y := x) h.baseRing.one hx

end Bimodule

namespace LayerView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}
    {s : ∀ i, (L i).Section}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (L i).base}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (L i).V}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W (M i))}
    (h : LayerView Γ s c v w)
include h

theorem static (y : ∀ i, (L i).V)
    (hy : Word Γ (fun i => vector (V := (L i).V) (v i) (-(y i))))
    (clear : ∀ i, IsSemisimpleRing (L i).base) :
    Static Γ (fun i => (s i).setup (c i) (v i) (w i) (y i) (clear i)) := by
  let _ := clear
  exact (LayerView.augmented h).static (fun i => (1,-y i)) (Bimodule.pair h (fun i => -y i) hy)

end LayerView

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
