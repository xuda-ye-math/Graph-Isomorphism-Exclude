module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Layer
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Total
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Representation
public import GITheory.Auxiliary.SingleExponential.Linearization.AffineAction

@[expose] public section

/-!
# The matrix of a matched layer lift

The coefficient conjugation and the two parts of the layer
action determine the matrix on the augmented space. Passing to
the inverse on this space gives the faithful action on forms.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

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

variable {G : α → Type} [∀ i, Group (G i)] (S : ∀ i, (L i).Lifts (G i))
    (y : ∀ i, (L i).V)

section

variable (g : ∀ i, (S i).group)
    (ha : Map (V := fun i => (L i).V) (W := fun i => (L i).V) Γ v v (fun i => (L i).act ((S i).motion (g i))))
    (hr : Word Γ (fun i => vector (w i) ((L i).image ((S i).motion (g i))).val))
    (ht : Word Γ (fun i => vector (V := (L i).V) (v i) ((S i).shift (y i) ((S i).label (g i)))))
include ha hr ht

theorem total : Map (V := fun i => ↥(L i).base × (L i).V)
    (W := fun i => ↥(L i).base × (L i).V) Γ (fun i => productBasis (c i) (v i))
    (fun i => productBasis (c i) (v i)) (fun i => (S i).total (s i) (y i) (g i)) := by
  have tw := Bimodule.twist h (fun i => (L i).image ((S i).motion (g i))) hr
    (fun i => (S i).twist (g i)) (fun i => (S i).twist_apply (g i))
  exact Bimodule.total h _ tw _ ha _ ht _
    (fun i x => (S i).total_pair (s i) (y i) (g i) x.1 x.2)

variable [∀ i, Finite (M i)] (hy : ∀ i, (L i).linear (y i) = (L i).delta)

theorem matrix : Word Γ (fun i => vector ((s i).augmented.matrixBasis (productBasis (c i) (v i)) (c i) (w i)).2
    (((S i).action (s i) (y i) (hy i)).matrix (g i)).val) :=
  (LayerView.augmented h).matrix (H := fun i => ↥(S i).group)
    (fun i => (S i).action (s i) (y i) (hy i)) g
    (LayerView.total h S y g ha hr ht) hr

end

variable [∀ i, Finite (M i)] (hy : ∀ i, (L i).linear (y i) = (L i).delta)

theorem picked (a : ∀ i, G i)
    (ha : Map (V := fun i => (L i).V) (W := fun i => (L i).V) Γ v v (fun i => (L i).act ((S i).choose (a i))))
    (hr : Word Γ (fun i => vector (w i) ((L i).image ((S i).choose (a i))).val))
    (ht : Word Γ (fun i => vector (V := (L i).V) (v i) ((S i).shift (y i) (a i)))) :
    Word Γ (fun i => vector ((s i).augmented.matrixBasis (productBasis (c i) (v i)) (c i) (w i)).2
      (((S i).action (s i) (y i) (hy i)).matrix ((S i).picked (a i))).val) :=
  LayerView.matrix h S y (fun i => (S i).picked (a i)) ha hr ht hy

end LayerView

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
