module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Selected

@[expose] public section

/-!
# Recovering both lists of aligned matrices

The lifted label is chosen by the same matched-motion calculation
used for the original paired operators. This gives a direct
calculation of the representation at each displayed generator.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}
    (s : ∀ i, (L i).Section)
    (c : ∀ i, IndexedBasis (ZMod (p i)) (L i).base)
    (v : ∀ i, IndexedBasis (ZMod (p i)) (L i).V)
    (w : ∀ i, IndexedBasis (ZMod (p i)) (W (M i)))

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (M i)]
    (q : ∀ i, List (G i))
    (S : ∀ i, (L i).Lifts (G i))
    (y : ∀ i, (L i).V) (hy : ∀ i, (L i).linear (y i) = (L i).delta)

structure Matrices (Γ : Formula.Context α) : Prop where
  rows : Word Γ (fun i => BasisRAM.matrix ((s i).augmented.matrixBasis (productBasis (c i).2 (v i).2) (c i).2 (w i).2).2
      ((q i).map fun a => (((S i).action (s i) (y i) (hy i)).matrix ((S i).picked a)).val))

structure At (a : ∀ i, G i) (Γ : Formula.Context α) : Prop where
  row : Word Γ (fun i => vector ((s i).augmented.matrixBasis (productBasis (c i).2 (v i).2) (c i).2 (w i).2).2 (((S i).action (s i) (y i) (hy i)).matrix ((S i).picked (a i))).val)

theorem LayerView.atLabel
    (h : LayerView Γ s (fun i => (c i).2) (fun i => (v i).2) (fun i => (w i).2))
    (a : ∀ i, G i) (g : ∀ i, (L i).motions)
    (lift : ∀ i, (S i).choose (a i) = g i)
    (ha : Map (V := fun i => (L i).V) (W := fun i => (L i).V)
      Γ (fun i => (v i).2) (fun i => (v i).2) (fun i => (L i).act (g i)))
    (hr : Word Γ (fun i => vector (w i).2 ((L i).image (g i)).val))
    (ht : Word Γ (fun i => vector (V := (L i).V) (v i).2 ((L i).shifted (g i) (y i)))) :
    At s c v w S y hy a Γ := by
  constructor
  apply LayerView.picked h S y hy a
  · simp only [lift]
    exact ha
  · simp only [lift]
    exact hr
  · simp only [Layer.Lifts.shift,lift]
    exact ht

theorem list_matrices
    (hn : Num Γ (fun i => (q i).length))
    (h : At (α := Σ i, Fin (q i).length)
      (p := fun z => p z.1) (M := fun z => M z.1) (G := fun z => G z.1)
      (L := fun z => L z.1)
      (fun z => s z.1) (fun z => c z.1) (fun z => v z.1) (fun z => w z.1)
      (fun z => S z.1) (fun z => y z.1) (fun z => hy z.1) (fun z => (q z.1).get z.2)
      (Γ.bindFin fun i => (q i).length)) :
    Matrices s c v w q S y hy Γ :=
  ⟨BasisRAM.list_map (l := q) (b := fun i => ((s i).augmented.matrixBasis (productBasis (c i).2 (v i).2) (c i).2 (w i).2).2)
    (f := fun i a => (((S i).action (s i) (y i) (hy i)).matrix ((S i).picked a)).val) hn h.row⟩

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
