module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Product
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Input
public import GITheory.Auxiliary.SingleExponential.Linearization.Augment

@[expose] public section

/-!
# Displayed layer data before adjoining the coefficient coordinate

The two action tables are packed matrices on the translation
space. The multiplication table of the coefficient ring is
computed from the given inclusion into the residue algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {R V : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (R i)}

structure Bimodule (Γ : Formula.Context α)
    (E : ∀ i, Actions (ZMod (p i)) (C i) (C i) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (R i)) : Prop where
  ring : Nonunit.Visible Γ w
  inclusion : Map Γ c w (fun i => (C i).val.toLinearMap)
  layer : Shown (V := fun i => (V i)) Γ v
  left : Map Γ c (fun i => EvaluationRAM.Rectangle.basis (v i) (v i))
    (fun i => (E i).left.toLinearMap)
  right : Map Γ c (fun i => EvaluationRAM.Rectangle.basis (v i) (v i))
    (fun i => (E i).right.toLinearMap.comp (opLinearEquiv (ZMod (p i))).toLinearMap)

namespace Bimodule

variable
    {E : ∀ i, Actions (ZMod (p i)) (C i) (C i) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (R i)}
    (h : Bimodule Γ E c v w)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Bimodule Δ (fun j => E (e j)) (fun j => c (e j)) (fun j => v (e j)) (fun j => w (e j)) :=
  ⟨h.ring.weaken f,h.inclusion.weaken f,h.layer.weaken f,h.left.weaken f,h.right.weaken f⟩

theorem liftFin (d : α → ℕ) :
    Bimodule (Γ.bindFin d) (fun z => E z.1) (fun z => c z.1) (fun z => v z.1) (fun z => w z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem baseRing : Nonunit.Visible Γ c :=
  restricted h.ring (fun i => (C i).val) (fun _ => Subtype.val_injective) h.inclusion

theorem space : Shown (V := fun i => ↥(C i) × (V i))
    Γ (fun i => productBasis (c i) (v i)) :=
  Product.shown h.inclusion.source h.layer

theorem point : Word Γ (fun i => vector (productBasis (c i) (v i)) (1,0)) :=
  Product.pair (a := c) (b := v)
    (x := fun _ => 1) (y := fun _ => 0) h.baseRing.one (Elimination.zero_row _ h.layer.width)

theorem leftAt (x : ∀ i, (C i)) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ v v (fun i => (E i).left (x i)) :=
  h.layer.linearMap h.layer _ (h.left.apply x hx)

theorem rightAt (x : ∀ i, (C i)) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ v v (fun i => (E i).post (x i)) :=
  h.layer.linearMap h.layer _ (h.right.apply x hx)

end Bimodule

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
