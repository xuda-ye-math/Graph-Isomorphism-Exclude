module

public import Isomorphism.SingleExponential.Auxiliary.Components.Preimage

@[expose] public section

/-!
# Physical endpoint tests

Each algebra projection is computed by elimination on one rectangle.
The same calculation returns a basis of the full linear projection,
including all singular elements, for later simultaneous tests.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

abbrev Subbasis {α : Type} (Γ : Context α) {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (C : ∀ i, Submodule (ZMod (p i)) (V i)) :=
  BasisRAM.Map Γ (fun i => (standardBasis (b i) (C i)).2) b (fun i => (C i).subtype)

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    (q : Comparison p G X W)
    (z : q.Address)

abbrev leftFactor := cornerBasis q.bBasis.2 z.1
abbrev rightFactor := cornerBasis q.aBasis.2 z.2
abbrev leftK := Endpoints.left q.P q.R q.x.val z
abbrev rightK := Endpoints.right q.P q.R q.x.val z

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

namespace Marked

variable {z : ∀ i, (q i).Address} (u : Marked Γ q z) (h : View Γ q)
include u h

theorem pre :
    BasisRAM.Map Γ (fun i => ((q i).leftFactor (z i)).2) (fun i => (q i).ambient.2)
      (fun i => Endpoints.pre (q i).P (q i).R (q i).x.val (z i)) := by
  let d := fun i => ((q i).leftFactor (z i)).1
  have a := (u.leftCorner h).inclusion.thenMap h.second
  refine ⟨a.source,a.target,a.source.collect _
    (fun i => Endpoints.pre (q i).P (q i).R (q i).x.val (z i)) ?_⟩
  exact (h.algebra.liftFin d).mul _ _
    ((a.liftFin d).atBasis Sigma.snd (Num.finIndex Γ d)) ((u.cut h _ h.source).liftFin d)

theorem post :
    BasisRAM.Map Γ (fun i => ((q i).rightFactor (z i)).2) (fun i => (q i).ambient.2)
      (fun i => Endpoints.post (q i).P (q i).R (q i).x.val (z i)) := by
  let d := fun i => ((q i).rightFactor (z i)).1
  have a := (u.rightCorner h).inclusion.thenMap h.first
  refine ⟨a.source,a.target,a.source.collect _
    (fun i => Endpoints.post (q i).P (q i).R (q i).x.val (z i)) ?_⟩
  exact (h.algebra.liftFin d).mul _ _ ((u.cut h _ h.source).liftFin d)
    ((a.liftFin d).atBasis Sigma.snd (Num.finIndex Γ d))

theorem leftK :
    Subbasis Γ (fun i => ((q i).leftFactor (z i)).2)
      (fun i => ((q i).leftK (z i)).toSubmodule) :=
  matching (u.pre h) (u.post h) _ (fun _ => Endpoints.left_space _ _ _ _)

theorem rightK :
    Subbasis Γ (fun i => ((q i).rightFactor (z i)).2)
      (fun i => ((q i).rightK (z i)).toSubmodule) :=
  matching (u.post h) (u.pre h) _ (fun _ => Endpoints.right_space _ _ _ _)

theorem leftTop : Num Γ (fun i => bit ((q i).leftK (z i) = ⊤)) :=
  topTest (fun i => (q i).leftK (z i)) (u.leftK h)

theorem rightTop : Num Γ (fun i => bit ((q i).rightK (z i) = ⊤)) :=
  topTest (fun i => (q i).rightK (z i)) (u.rightK h)

theorem both : Num Γ (fun i => bit ((q i).leftK (z i) = ⊤ ∧ (q i).rightK (z i) = ⊤)) :=
  bit_and (u.leftTop h) (u.rightTop h)

end Marked
end GI.RAM.Auxiliary.SingleExponential.Components
