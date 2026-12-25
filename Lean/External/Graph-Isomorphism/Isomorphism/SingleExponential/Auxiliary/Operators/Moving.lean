module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Product
public import Isomorphism.SingleExponential.Auxiliary.Operators.Fixed

@[expose] public section

/-!
# Physical moving-center reduction

Read the factor masks supplied by the forest inspector. A trivial
label group immediately uses bounded source orbits. Otherwise the
three balanced masks give the six comparisons on moving centers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart


open GI.Position.BudgetTest Affine.Principal

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {u : α → ℕ} {ρ : ∀ i, RightAction (f i).K (Fin (u i))} {o : ∀ i, Fin (u i)}
variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K C V : α → Type} [∀ i, Field (K i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, Finite (V i)] [∀ i, Finite (C i)] [∀ i, Finite (K i)]
    {B : ∀ i, Coefficients (K i) ((ρ i).stabilizer (o i)) (C i)}

namespace Situated

variable
    {t : ∀ i, Fin (u i) → (f i).K} {l : ∀ i, List ((ρ i).stabilizer (o i))}
    {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {x y : ∀ i, Fin (u i) → V i}
    (h : Situated Γ t l P b c x y) {out : α → Bits}
include h

theorem by_run (proper : ∀ i, ∃ j, (P i).centralizer (x i j) ≠ ⊤)
    (a : ∀ i, Forest.Displayed (f i)) (masks : Word Γ (fun i => DomainWire.encode (a i)))
    (z : Branches Γ (fun i => ordered (f i)) (fun i => labels ((ρ i).stabilizer (o i))) c
      (fun i => run (o i) (t i) (h.reach i) (l i) (h.anchor.top i)
        (P i) (b i) (c i) (x i) (y i) (h.one i) (h.two i) (proper i) (a i)) out) :
    Word Γ out := by
  apply by_displayed a masks
  · intro β e v he
    apply (h.reindex e).by_direct (fun i => proper (e i))
      (fun i => trivial_bound (o (e i)) (P (e i)) (x (e i)) (v i))
    exact z.reindex e (fun i => by rw [he]; rfl)
  intro β e hp k d small w lo hi he _ hw
  apply (h.reindex e).by_product (d := w) hw lo (fun i => proper (e i))
  exact z.reindex e (fun i => by rw [he]; rfl)

end Situated
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
