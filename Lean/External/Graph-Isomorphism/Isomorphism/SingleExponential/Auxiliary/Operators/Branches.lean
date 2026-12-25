module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Chart
public import Isomorphism.SingleExponential.Auxiliary.Operators.Families
public import Isomorphism.SingleExponential.Auxiliary.Operators.Orbits
public import Isomorphism.SingleExponential.Auxiliary.Operators.Collect

@[expose] public section

/-!
# Reading the result of a moving-center test

A full joint comparison exposes the native leaf at every index.
In the other branch all endpoint pairs and all supported tails are
available to the smaller solver.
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
    {G H K C V : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, Field (K i)] [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {p n m s u : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {A : ∀ i, Chart (ρ i) (H i)}
    {x y : ∀ i, Fin (u i) → V i}

structure Branches (Γ : Formula.Context α) (π : ∀ i, G i →* Perm (s i))
    (v : ∀ i, H i →* Perm (s i)) (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (z : ∀ i, Outcome (A i) (P i) (x i) (y i) (s i) (n i) (p i))
    (out : α → Bits) : Prop where
  proper : ∀ {β : Type} (e : β → α) (Q : ∀ i, Question (P (e i)))
    (R : ∀ i, Relaxation (A (e i)) (Q i) (x (e i)) (y (e i))),
    (∀ i, z (e i) = .proper (Q i) (R i)) →
    AtCenters (Γ.reindex e) (fun i => π (e i)) (fun i => c (e i)) R →
    Word (Γ.reindex e) (out ∘ e)
  cut : ∀ {β : Type} (e : β → α) (Q : ∀ i, Question (P (e i)))
    (strict : ∀ i, (A (e i)).joint (Q i) (x (e i)) (y (e i)) ≠ Set.univ)
    (W : ∀ i, Queries (Q i) (x (e i)) (y (e i)) (s (e i)) (n (e i)) (p (e i))),
    (∀ i, z (e i) = .cut (Q i) (strict i) (W i)) →
    Executable (Γ.reindex e) (fun i => v (e i)) W → Word (Γ.reindex e) (out ∘ e)

variable {π : ∀ i, G i →* Perm (s i)} {v : ∀ i, H i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {z : ∀ i, Outcome (A i) (P i) (x i) (y i) (s i) (n i) (p i)}
    {out : α → Bits} (h : Branches Γ π v c z out)
include h

theorem Branches.reindex (e : β → α)
    {z' : ∀ i, Outcome (A (e i)) (P (e i)) (x (e i)) (y (e i)) (s (e i)) (n (e i)) (p (e i))}
    (he : ∀ i, z (e i) = z' i) :
    Branches (Γ.reindex e) (fun i => π (e i)) (fun i => v (e i)) (fun i => c (e i)) z'
      (out ∘ e) where
  proper f Q R eq := h.proper (e ∘ f) Q R (fun i => (he (f i)).trans (eq i))
  cut f Q strict W eq := h.cut (e ∘ f) Q strict W (fun i => (he (f i)).trans (eq i))

end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
