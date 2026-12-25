module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Obtain

@[expose] public section

/-!
# Four observable outcomes of the fixed-center algorithm

The continuation receives either a terminal proof, a visible native
leaf, or a ready smaller request. It can consume these in any larger
calculation returning a word.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection


open GI.Faithful

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p m s : α → ℕ} [∀ i, Fact (p i).Prime]
    {G C : α → Type} [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (ZMod (p i)) (C i)]
variable {K V : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := G i) (C := C i)) (V i)}
    {x y : ∀ i, V i}
    {n : α → ℕ}

structure Continuation (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (s i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (t : ∀ i, Result (P i) (x i) (y i) (s i) (n i) (p i)) (out : α → Bits) : Prop where
  reject : ∀ {β : Type} (e : β → α)
    (a : ∀ i, (P (e i)).exactTest.solutions (x (e i)) (y (e i)) = ∅),
    (∀ i, t (e i) = .reject (a i)) → Word (Γ.reindex e) (out ∘ e)
  all : ∀ {β : Type} (e : β → α)
    (a : ∀ i g z, (P (e i)).move g z (x (e i)) = x (e i))
    (b : ∀ i g z, (P (e i)).move g z (x (e i)) = y (e i)),
    (∀ i, t (e i) = .all (a i) (b i)) → Word (Γ.reindex e) (out ∘ e)
  proper : ∀ {β : Type} (e : β → α) (Q : ∀ i, Question (P (e i)))
    (R : ∀ i, Relaxation (Chart.single (G (e i))) (Q i) (fun _ => x (e i)) (fun _ => y (e i))),
    (∀ i, t (e i) = .proper (Q i) (R i)) →
    FixedNative (Γ.reindex e) (fun i => u (e i)) (fun i => c (e i)) R →
    Word (Γ.reindex e) (out ∘ e)
  cut : ∀ {β : Type} (e : β → α)
    (r : ∀ i, Smaller ((P (e i)).exactTest.solutions (x (e i)) (y (e i)))
      (s (e i)) (n (e i)) (p (e i))),
    (∀ i, t (e i) = .cut (r i)) →
    Ready (Γ.reindex e) (fun i => u (e i)) r → Word (Γ.reindex e) (out ∘ e)

theorem Continuation.reindex {u : ∀ i, G i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {t : ∀ i, Result (P i) (x i) (y i) (s i) (n i) (p i)} {out : α → Bits}
    (h : Continuation Γ u c t out) (e : β → α)
    {t' : ∀ i, Result (P (e i)) (x (e i)) (y (e i)) (s (e i)) (n (e i)) (p (e i))}
    (he : ∀ i, t (e i) = t' i) :
    Continuation (Γ.reindex e) (fun i => u (e i)) (fun i => c (e i)) t' (out ∘ e) where
  reject f a z := h.reject (e ∘ f) a (fun i => (he (f i)).trans (z i))
  all f a b z := h.all (e ∘ f) a b (fun i => (he (f i)).trans (z i))
  proper f Q R z := h.proper (e ∘ f) Q R (fun i => (he (f i)).trans (z i))
  cut f r z := h.cut (e ∘ f) r (fun i => (he (f i)).trans (z i))

end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
