module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Matrices
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Visible
public import GIReduce.Auxiliary.SingleExponential.Linearization.Aligned

@[expose] public section

/-!
# Initial displayed state of a higher layer

The same generator matrices are used on both sides. The residue
offset in each case is the image of the left identity witness.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open GI.Auxiliary.Residue RefinementRAM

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
    (t : ∀ i, (L i).Target)
    (clear : ∀ i, IsSemisimpleRing (L i).base)
    {E B : ∀ i, Family (ZMod (p i)) (G i) (M i)} {z : ∀ i, (M i)ˣ}
    (o : ∀ i, (E i).Origin (B i) (z i) (L i).before)
    (e : ∀ i, (E i).coeff = (L i).first) (b : ∀ i, (B i).coeff = (L i).second)
    (ht : ∀ i, (t i).u = (o i).target)
    (valid : ∀ i a g, (E i).allows a ((L i).P g) → (B i).allows a ((L i).B g) →
      (S i).valid a g)

structure Initial (Γ : Formula.Context α) : Prop where
  current :
    let _ : ∀ i, Finite (s i).augmented.ambient :=
      fun i => (s i).finite (c i).2 (v i).2 (w i).2
    Current Γ q (fun i => (S i).aligned (s i) (y i) (hy i) (t i) (clear i)
      (c i).2 (v i).2 (w i).2 (o i) (e i) (b i) (ht i) (valid i))

theorem LayerView.initial
    (h : LayerView Γ s (fun i => (c i).2) (fun i => (v i).2) (fun i => (w i).2))
    (target : Word Γ (fun i => vector (V := (L i).V) (v i).2 ((t i).moved (y i))))
    (offset : Word Γ (fun i => vector (w i).2 (bar (ZMod (p i)) (o i).left.val)))
    (rows : Matrices s c v w q S y hy Γ) :
    Initial s c v w q S y hy t clear o e b ht valid Γ := by
  let _ : ∀ i, Finite (s i).augmented.ambient :=
    fun i => (s i).finite (c i).2 (v i).2 (w i).2
  have d := LayerView.augmented h
  have y' := d.embedAt (fun i => (1,(t i).moved (y i)))
    (Bimodule.pair h (fun i => (t i).moved (y i)) target)
  exact ⟨⟨d.coefficients,d.coefficients,y',rows.rows,rows.rows,offset,offset⟩⟩

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
