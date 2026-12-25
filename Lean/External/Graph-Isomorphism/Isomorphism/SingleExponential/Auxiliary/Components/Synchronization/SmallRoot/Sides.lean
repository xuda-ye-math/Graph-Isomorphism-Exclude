module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Stages
public import Isomorphism.SingleExponential.Auxiliary.Operators.Supported
public import Isomorphism.SingleExponential.Auxiliary.Site.Setup
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Sides

@[expose] public section

/-!
# The first factor inside a center stabilizer

On a frame with three independent parts take the first part, intersect it
with the stabilizer of the center of the first child and pass to the
commutator subgroup. The field motion is trivial on it. A frame with a
trivial group contributes the empty list.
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

section

variable {w : Site} (a : Part w) {r : Hand} (B : a.q.DemandAt r)

/-- The displayed generators of the center stabilizer, inside it. -/
abbrev centerGens : List (Tree.centerStab B) :=
  Covering.inside (Tree.centerStab B) (Tree.rootCenterGens B a.q.gens a.q.top)
    (Tree.rootCenterGens_eq B a.q.gens a.q.top)

/-- Generators of the first factor inside the center stabilizer. -/
def firstSide (three : Display w.x (Fin 3)) : List w.x.K :=
  (Centers.commutators three (Tree.centerStab B) (a.centerGens B) Parts.first).map
    (Tree.centerStab B).subtype

theorem firstSide_le (three : Display w.x (Fin 3)) :
    listGroup (a.firstSide B three) ≤ Tree.centerStab B := by
  rw [firstSide, listGroup_map]
  exact Subgroup.map_subtype_le _

/-- The list used for the blocks of children. -/
def sideAt (d : Displayed w.x) : List w.x.K :=
  match d with
  | .trivial _ => []
  | .product _ _ _ _ three _ _ => a.firstSide B three

theorem sideAt_le (d : Displayed w.x) : listGroup (a.sideAt B d) ≤ Tree.centerStab B := by
  cases d with
  | trivial _ =>
    change Subgroup.closure {g : w.x.K | g ∈ ([] : List w.x.K)} ≤ _
    rw [Subgroup.closure_le]
    intro g hg
    exact absurd hg List.not_mem_nil
  | product _ _ _ _ three _ _ => exact a.firstSide_le B three

end

/-- The first factor as a choice of lists. -/
def firstSides : SideList where
  list d a _ B := a.sideAt B d
  le d a _ B := a.sideAt_le B d

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
