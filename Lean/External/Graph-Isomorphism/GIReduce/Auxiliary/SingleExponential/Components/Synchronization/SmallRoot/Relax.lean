module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Data
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Radical

@[expose] public section

/-!
# The radical relaxation at the reduction level

The radical relaxation keeps the index set, the action and the centers of
a demand. It therefore keeps the center stabilizer, every deck center and
every level over the demand. Linear demands stay linear, so the direct row
tests and their deterministic lifts apply to the relaxed demand unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W] [Algebra (ZMod p) W] [Finite W]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    (h : Ring.jacobson (A.rules.K A.first) ≠ ⊥)

theorem radicalDemand_linear (lin : A.Linear) : (radicalDemand A h).Linear :=
  center_le_radicalDemand A h lin

theorem centerStab_radicalDemand : centerStab (radicalDemand A h) = centerStab A := rfl

theorem deckCenter_radicalDemand (D : Deck G) :
    deckCenter (radicalDemand A h) D = deckCenter A D := rfl

/-- A deck over the centers of a demand is a deck over the centers of its relaxation. -/
theorem deck_le_radicalDemand {D : Deck G} (hJ : D.J ≤ centerStab A) :
    D.J ≤ centerStab (radicalDemand A h) := hJ

/-- Success of the direct row test is kept by the relaxation. -/
theorem deckLevel_radicalDemand {D : Deck G} (hJ : D.J ≤ centerStab A) {l : List G}
    (s : (deckLevel A D hJ).Successful A.rules l) :
    (deckLevel (radicalDemand A h) D hJ).Successful (radicalDemand A h).rules l := by
  refine ⟨fun j g hg => ?_, fun j => ?_⟩
  · obtain ⟨u, hu⟩ := s.source j g hg
    exact ⟨u, fun z hz => radicalLeaves_S_subset A.rules _ z _ (hu z hz)⟩
  · obtain ⟨v, hv⟩ := s.target j
    exact ⟨v, fun z hz => radicalLeaves_T_subset A.rules _ z _ (hv z hz)⟩

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
