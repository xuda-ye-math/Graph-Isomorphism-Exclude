module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Pass
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.DerivedDeck
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.CenterFiber

@[expose] public section

/-!
# Derived occurrences of the same corner
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module
open GI.Auxiliary.Residue GI.FiniteAlgebra
open Aggregate Arrows
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open Covering GI.Auxiliary.SingleExponential.Components.Synchronization.Tree


variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W]
    [Finite W] {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) {s : ℕ} [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]

variable [Finite G] (l : List G) (hl : listGroup l = ⊤)
    (π : G →* Equiv.Perm (Fin s)) (inj : Function.Injective π)

local notation "D" => derivedDeck A l hl π inj

theorem placed :
    Place (vertex P R d).motion (A.c A.first) (D).action (deckBase D) (D).rep where
  reach := act_base_rep (derivedDeck_unitBase A l hl π inj)
  fixes := by
    rw [stabilizer_base (derivedDeck_unitBase A l hl π inj)]
    exact derivedDeck_fix A l hl π inj
  stable := by
    rw [stabilizer_base (derivedDeck_unitBase A l hl π inj),derivedDeck_J]
    intro a ha g hg
    obtain ⟨b,hb,rfl⟩ := hg
    let u : centerStab A := ⟨a,ha⟩
    have n : (commutator (centerStab A)).Normal := inferInstance
    exact ⟨u*b*u⁻¹,n.conj_mem b hb u,rfl⟩

abbrev arguments := (placed A l hl π inj).fiber (centerFiber A)

section

variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    (L : Place (vertex P R d).motion (A.c A.first) α o t)
    (E : Deck G)

/-- Choose a derived occurrence using the canonical representative of the center. -/
def point (h : t o = 1) (z : E.Index) :
    Occurrence (vertex P R d).labels (A.c A.first) t (deckCenter A E z) :=
  ⟨α.act o (E.rep z),by rw [L.home,h,(vertex P R d).labels.act_one]; rfl⟩

end

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
