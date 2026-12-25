module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Bridge.Model
public import GITheory.Auxiliary.SingleExponential.Components.Demand

@[expose] public section

/-!
# Center spaces of a linear demand

The simple corners at the chosen endpoint of a pair of families carry the
motion of the family. Its center spaces depend only on the endpoint. A
demand whose leaf kernels contain the corner centers is transported to a
linear leaf system on these center spaces, and the corrections of genuine
source and target comparisons lie in the transported cosets.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Ideals Aggregate Module

variable {F G W : Type} [Field F] [Finite F] [Group G] [Ring W] [Algebra F W] [Finite W]

/-- The center spaces at the chosen endpoint. -/
abbrev endpointData (P R : Family F G W) (d : Hand)
    [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] :
    CenterData F G (vertex P R d).Center :=
  centerData (vertex P R d).motion

/-- The coordinate isomorphism of a corner at the chosen endpoint, on units. -/
abbrev endpointUnit (P R : Family F G W) (d : Hand)
    [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] (i : (vertex P R d).Center) :
    (Corner i)ˣ →* ((endpointData P R d).CornerRing i)ˣ :=
  cu (vertex P R d).motion i

variable {P R : Family F G W} {x y : W} {d : Hand}
    [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    (A : Demand P R x y d)
    (hlin : ∀ z, Subalgebra.center F (Corner (A.c z)) ≤ A.rules.K z)

/-- The linear leaf system of a demand whose kernels contain the corner centers. -/
def demandLeaves : LinearLeaves (endpointData P R d) A.action A.c :=
  linearLeaves (vertex P R d).motion A.rules hlin A.trans

theorem demandLeaves_K (z : A.Index) (a : Corner (A.c z)) :
    corner (vertex P R d).motion (A.c z) a ∈ (demandLeaves A hlin).leaves.K z ↔
      a ∈ A.rules.K z :=
  mem_leafK (vertex P R d).motion A.rules

/-- Corrections of genuine source comparisons lie in the transported source cosets. -/
theorem demand_source {g : G} {p r : Wˣ} (h : Pass P R x x g p r) (i : A.Index) :
    endpointUnit P R d (A.c i) ((vertex P R d).correction (A.c i) (allowed d h)) ∈
      (demandLeaves A hlin).leaves.S i g :=
  map_mem_S (vertex P R d).motion A.rules hlin (A.source h i)

/-- Corrections of genuine target comparisons lie in the transported target cosets. -/
theorem demand_target {g : G} {p r : Wˣ} (h : Pass P R x y g p r) (i : A.Index) :
    endpointUnit P R d (A.c i) ((vertex P R d).correction (A.c i) (allowed d h)) ∈
      (demandLeaves A hlin).leaves.T i g :=
  map_mem_T (vertex P R d).motion A.rules hlin (A.target h i)

/-- The common corner dimension in terms of the center space. -/
theorem demand_size (i : A.Index) :
    A.size = finrank ((endpointData P R d).K (A.c i)) ((endpointData P R d).P (A.c i)) ^ 2 *
      finrank F ((endpointData P R d).K (A.c i)) :=
  (A.common i).symm.trans (finrank_corner (vertex P R d).motion (A.c i))

end GI.Auxiliary.SingleExponential.Components.Synchronization.Bridge
