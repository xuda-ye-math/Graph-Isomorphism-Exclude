module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Display
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Relax

@[expose] public section

/-!
# Displayed relaxations

A visible relaxation exposes its branch, the original and the relaxed
leaves, and the operators needed to replay each leaf. On the radical
branch the operators are simply the original leaf algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Ideals Aggregate

section Data

variable {p s : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W] {P R : Family (ZMod p) G W} {x y : W}
    {d : Hand} {A : Demand P R x y d}

def tag (v : Relaxation A s) : ℕ :=
  match v with
  | .radical _ _ => 0
  | .pencil _ => 1

def tests (v : Relaxation A s) (z : A.Index) : Submodule (ZMod p) (Corner (A.c z)) :=
  match v with
  | .radical _ _ => (A.rules.K z).toSubmodule
  | .pencil B => B.T z

end Data

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]

structure Visible (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (v : ∀ i, Relaxation (A i) (Fintype.card (X i))) : Prop where
  source : Listed Γ q d A
  listed : Listed Γ q d (fun i => (v i).result)
  branch : Num Γ (fun i => tag (v i))
  read : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ i, (A (e i)).Index, Num Δ (fun i => (z i).val) →
      Subbasis Δ (fun i => ((q (e i)).localBasis d ((A (e i)).c (z i))).2)
        (fun i => tests (v (e i)) (z i))

namespace Visible

variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    {v : ∀ i, Relaxation (A i) (Fintype.card (X i))} (h : Visible Γ q d A v)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Visible Δ (fun i => q (e i)) d (fun i => A (e i)) (fun i => v (e i)) where
  source := h.source.weaken f
  listed := h.listed.weaken f
  branch := h.branch.weaken f
  read t := h.read (e := e ∘ _) ⟨t.port ∘ f.port, fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem atRow (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2) (fun i => tests (v i) (z i)) :=
  h.read (e := id) ⟨id, fun _ _ => rfl⟩ z hz

end Visible

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
