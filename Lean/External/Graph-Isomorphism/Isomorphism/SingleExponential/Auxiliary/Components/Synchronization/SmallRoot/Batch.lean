module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Sides
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pinned
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Restore

@[expose] public section

/-!
# Rows and tails for both failed radical tests

The two tests differ in the active side and the deck of rows.
On either deck the other side is restricted to fix the first child.
This keeps the action on the base row pointwise trivial and costs at
most one extra factor of the number of children in the index.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

open GI.Auxiliary.Normalization GI.Position.BudgetTest

variable {w : Site} {r : Hand} {a : Part w}

/-- A failed radical test with one of the two supported actions. -/
structure IdealBatch {w : Site} (a : Part w) (r : Hand) where
  A : a.q.DemandAt r
  hr : Ring.jacobson (A.rules.K A.first) ≠ ⊥
  D : Deck w.x.K
  le : D.J ≤ Tree.centerStab A
  failed : ¬(Tree.deckLevel (radicalDemand A hr) D le).Successful
    (radicalDemand A hr).rules a.q.gens
  three : Display w.x (Fin 3)
  d : Finset (Fin 3)
  pin : Cuts.Pinned three.parts (Tree.centerStab A) d A.action A.first D
  less : 4 * (three.domain d).card ≤ 3 * w.j.degree

namespace IdealBatch

variable (x : IdealBatch a r)

abbrev H := Tree.centerStab x.A
abbrev L := Tree.leafStab x.A
abbrev group := Centers.side x.three.parts x.H x.d
abbrev embed := Cuts.embed x.three.parts x.H x.d
abbrev passive := Cuts.passive x.three.parts x.H x.L x.d

theorem top : listGroup (a.centerGens x.A) = ⊤ :=
  Covering.inside_top _ _ _

abbrev gens := Centers.gens x.three x.H (a.centerGens x.A) x.top x.d

def supported (e : Finset (Fin 3)) :=
  (Centers.commutators x.three x.H (a.centerGens x.A) e).map x.H.subtype

theorem supported_eq (e : Finset (Fin 3)) :
    listGroup (x.supported e) = Cuts.active x.three.parts x.H e := by
  rw [supported, listGroup_map, Centers.commutators_eq _ _ _ x.top]

def passiveList := Sift.stabilizerList x.A.action x.A.first (x.supported x.dᶜ)

theorem passive_eq : listGroup x.passiveList = x.passive := by
  rw [passiveList, Sift.stabilizerList_correct, x.supported_eq]

abbrev body := Cuts.body x.three.parts x.H x.L x.d

theorem generated : listGroup (x.passiveList ++ x.supported x.d) = x.body := by
  rw [listGroup_append, x.passive_eq, x.supported_eq]

theorem index : x.body.index ≤ Cuts.cap w.j.degree x.A.n :=
  Cuts.bound _ _ _ _ a.q.π a.q.inj (Tree.centerStab_index_le x.A)
    (Tree.leafStab_index x.A).le

def tailDeck : Deck w.x.K :=
  Deck.build a.q.gens a.q.top x.body (x.passiveList ++ x.supported x.d)
    x.generated (Cuts.cap w.j.degree x.A.n) x.index

abbrev tails := x.tailDeck.reps

theorem length : x.tails.length ≤ Cuts.cap w.j.degree x.A.n := by
  rw [tails, ← x.tailDeck.size_eq, x.tailDeck.index]
  exact x.index

theorem cover : Covers (x.passive ⊔ x.embed.range) x.tails := by
  rw [embed, Cuts.range]
  intro g
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (x.tailDeck.complete (atCoset x.tailDeck.J g))
  exact ⟨t,ht,(cosets_iff _ _ _).mp e.symm⟩

theorem size : x.D.size ≤ x.A.n := by
  rw [x.D.index, ← Tree.leafStab_index x.A]
  exact Subgroup.index_antitone x.pin.leaf_le

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
