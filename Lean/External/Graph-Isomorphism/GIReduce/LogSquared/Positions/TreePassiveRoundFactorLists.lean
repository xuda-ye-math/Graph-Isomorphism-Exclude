module

public import GIReduce.LogSquared.Positions.TreePassiveRoundReconstruct
public import GITheory.Bound.Intersection.EnumerationCost

@[expose] public section

/-!
# Enumerate each axis from generators of its own minimal normal subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open GI.Faithful.Enumeration GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)]
    (gens : ∀ M : minima Q, List M.val) (top : ∀ M, listGroup (gens M) = ⊤)

def factorRead (i : Index P) : i.1.val →* simpleType P i :=
  (Pi.evalMonoidHom (fun _ => (P i.1).T) i.2).comp (P i.1).equivalence.toMonoidHom

omit [Fintype (minima Q)] [∀ i, DecidableEq (simpleType P i)] in
theorem factorRead_onto (i : Index P) : Surjective (factorRead P i) := by
  intro x
  obtain ⟨y,hy⟩ := (P i.1).equivalence.surjective (fun _ => x)
  exact ⟨y,congrFun hy i.2⟩

def factorSeeds (i : Index P) := (gens i.1).map (factorRead P i)

omit [Fintype (minima Q)] [∀ i, DecidableEq (simpleType P i)] in
include top in
theorem factorSeeds_top (i : Index P) : listGroup (factorSeeds P gens i) = ⊤ := by
  rw [factorSeeds,listGroup_map,top,Subgroup.map_top_of_surjective _ (factorRead_onto P i)]

variable [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q)
include hq h hw hr top in
def factorList (i : Index P) : CoverTable (simpleType P i) where
  rows := words (factorSeeds P gens i) (2^(r^2))
  all x := (complete (simple_order q hq P A t h hw hr i) _ x).mpr
    (by rw [factorSeeds_top P gens top]; trivial)
  unique := nodup _ _

omit [Fintype (minima Q)] in
include hq h hw hr in
theorem factorList_work {W : ℕ} (hw0 : 32 ≤ W) (hw1 : 2^(r^2) ≤ W)
    (hg : ∀ M, (gens M).length ≤ W) (i : Index P) :
    wordsCharge (factorSeeds P gens i) (2^(r^2)) ≤ W^9 :=
  words_charge_bound hw0 ((simple_order q hq P A t h hw hr i).trans hw1)
    (by rw [factorSeeds,List.length_map]; exact hg _) hw1

end Passive

end Mixed
end GI.LogSquared.Positions
end

