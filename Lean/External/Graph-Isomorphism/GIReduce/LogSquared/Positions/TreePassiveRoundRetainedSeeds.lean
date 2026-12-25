module

public import GIReduce.LogSquared.Positions.TreePassiveRoundReadBridge

@[expose] public section

/-!
# Use the same coset scan for the outer representatives and the subgroup generators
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

open GI.LogSquared.Models
variable [∀ i, DecidableEq (simpleType P i)] (tables : ∀ i, CoverTable (simpleType P i))
    (b : ℕ)

open GI.Service GI.LogSquared.Coordinates
variable [DecidableEq Q] [DecidableEq G]
    {X : Type} [Fintype X] [DecidableEq X] (D : Domain G X)
    (roots : List G) (htop : listGroup roots = ⊤) (limit : ℕ)
    (enough : (retained q P omitSet).index ≤ limit)
local notation "check₀" => subgroupTest_ok P tables q omitSet
local notation "H₀" => retained q P omitSet

def keepTails := tails _ _ check₀ roots limit
def keepGens := D.reduce (smallGenerators _ _ check₀ roots limit)

include htop enough in
theorem keep_output :
    RightCosets.Output H₀ (keepTails q P omitSet tables roots limit)
      (keepGens q P omitSet tables D roots limit) ∧
    (keepTails q P omitSet tables roots limit).length = (H₀).index ∧
    (keepGens q P omitSet tables D roots limit).length ≤ Fintype.card X^2 := by
  have he := RightCosets.output _ _ check₀ roots limit htop enough
  exact ⟨⟨he.covers,he.distinct,by rw [keepGens,Domain.reduce_eq,he.generated]⟩,
    RightCosets.count _ he.distinct he.covers,D.reduce_bound _⟩

def keepSeeds := asMembers H₀ (keepGens q P omitSet tables D roots limit)
  (keep_output q P omitSet tables D roots htop limit enough).1.generated

theorem keepSeeds_top :
    listGroup (keepSeeds q P omitSet tables D roots htop limit enough) = ⊤ :=
  asMembers_generated _ _ _

theorem keepSeeds_size :
    (keepSeeds q P omitSet tables D roots htop limit enough).length ≤ Fintype.card X^2 := by
  rw [keepSeeds,asMembers,List.length_map,List.length_attach]
  exact (keep_output q P omitSet tables D roots htop limit enough).2.2

end Passive

end Mixed
end GI.LogSquared.Positions
end

