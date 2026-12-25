module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Deck
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Return

@[expose] public section

/-!
# One native demand per center after the derived comparison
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
variable {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}
    (L : Place (vertex P R d).motion (A.c A.first) α o t)
    (h : t o = 1) (E : Deck G) (hJ : E.J ≤ centerStab A)
    (b : ∀ c : (vertex P R d).Center, IndexedBasis (ZMod p) (Corner c))
    (B : Pencils A s)
    {Q : Question (baseAnchor L (centerFiber A) B)}
    (U : Operators.Relaxation L.chart Q (source (centerFiber A) B t) (target (centerFiber A) B t))
    (good : Natural Q)

def collapse : Descent L Q (source (centerFiber A) B t) (target (centerFiber A) B t)
    E.action (deckCenter A E) :=
  descend U (base_covariant L (centerFiber A) B good)
    (fun z g => (deckCenter_equivariant A hJ z g).symm)
    (point A L E h) (fun z => b (deckCenter A E z))

def demand : Demand P R x y d where
  n := E.size
  pos := List.length_pos_of_mem (E.complete (QuotientGroup.mk 1))
  action := E.action
  trans := E.trans
  c := deckCenter A E
  rules := (collapse A L h E hJ b B U good).leaves
  source u z := (collapse A L h E hJ b B U good).source_mem z _
    (accept_source L (centerFiber A) B Q u _ _)
  target u z := (collapse A L h E hJ b B U good).target_mem z _
    (accept_target L (centerFiber A) B Q u _ _)

theorem demand_injective (e : E.J = centerStab A) :
    Function.Injective (demand A L h E hJ b B U good).c :=
  deckCenter_injective A e

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
