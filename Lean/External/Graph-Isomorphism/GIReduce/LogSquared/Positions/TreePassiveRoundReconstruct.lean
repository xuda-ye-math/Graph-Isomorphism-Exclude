module

public import GIReduce.LogSquared.Positions.TreePassiveRoundRead

@[expose] public section

/-!
# Decide membership without an oracle for socle recognition or inverse coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.RadicalFree Function GI.FiniteAlgebra Subgroup
variable {Q : Type} [Group Q] [DecidableEq Q]
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (tables : ∀ i, CoverTable (simpleType P i))
variable {G : Type} [Group G] (q : G →* Q) (omitSet : Finset (Index P))

def layerTest (g : G) : Bool :=
  decide ((Upper.system P).product (locateAxis P tables (q g)) = q g)

theorem read_layer (g : layer q P) :
    locateAxis P tables (q g.val) = axes q P g := by
  rw [← axes_agree q P g,locate_product]

theorem layerTest_ok (g : G) : layerTest P tables q g ↔ g ∈ layer q P := by
  rw [layerTest,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩, fun hg => by
    rw [read_layer P tables q (⟨g,hg⟩ : layer q P)]
    exact axes_agree q P _⟩

variable [∀ i, DecidableEq (simpleType P i)]

def subgroupTest (g : G) : Bool :=
  layerTest P tables q g && decide (∀ i : omitSet, locateAxis P tables (q g) i.val = 1)

theorem subgroupTest_ok (g : G) :
    subgroupTest P tables q omitSet g ↔ g ∈ retained q P omitSet := by
  rw [subgroupTest,Bool.and_eq_true,layerTest_ok,decide_eq_true_eq]
  by_cases hg : g ∈ layer q P
  · rw [and_iff_right hg,retained_iff q P omitSet hg]
    have h : locateAxis P tables (q g) = axes q P ⟨g,hg⟩ := read_layer P tables q ⟨g,hg⟩
    rw [h]
    exact ⟨fun u => funext u,fun u i => congrFun u i⟩
  exact iff_of_false (fun h => hg h.1) (fun h => hg (retained_le q P omitSet h))

end Passive

end Mixed
end GI.LogSquared.Positions
end

