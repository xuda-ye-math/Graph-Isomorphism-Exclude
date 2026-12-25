module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFactorLists

@[expose] public section

/-!
# The surviving simple quotient of the retained group has precisely the old radical as kernel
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

abbrev Kept := {i : Index P // i ∉ omitSet}

def slice : retained q P omitSet →* layer q P :=
  Subgroup.inclusion (retained_le q P omitSet)

def remainder : retained q P omitSet →* ∀ i : Kept P omitSet, simpleType P i.val :=
  (selectedAxes q P (fun i : Kept P omitSet => i.val)).comp (slice q P omitSet)

include hq in
theorem remainder_onto : Surjective (remainder q P omitSet) := by
  classical
  intro y
  let f : ∀ i, simpleType P i := fun i => if h : i ∉ omitSet then y ⟨i,h⟩ else 1
  obtain ⟨g,hg⟩ := axes_onto q hq P f
  have hm : g.val ∈ retained q P omitSet := by
    apply (retained_iff q P omitSet g.property).mpr
    funext i
    change axes q P g i.val = 1
    rw [hg]
    exact dite_eq_right (not_not.mpr i.property)
  refine ⟨⟨g.val,hm⟩,funext fun i => ?_⟩
  change axes q P g i.val = y i
  rw [hg]
  exact dite_eq_left i.property

theorem remainder_ker :
    (remainder q P omitSet).ker = q.ker.subgroupOf (retained q P omitSet) := by
  ext x
  change (remainder q P omitSet) x = 1 ↔
    slice q P omitSet x ∈ q.ker.subgroupOf (layer q P)
  rw [← axes_ker,MonoidHom.mem_ker]
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ omitSet
    · have he := (retained_iff q P omitSet (slice q P omitSet x).property).mp x.property
      exact congrFun he ⟨i,hi⟩
    exact congrFun h ⟨i,hi⟩
  · intro h
    exact funext fun i => congrFun h i.val

theorem radical_retained : q.ker ≤ retained q P omitSet := by
  intro x hx
  have hl : x ∈ layer q P := by
    change q x ∈ (Upper.system P).product.range
    rw [MonoidHom.mem_ker.mp hx]
    exact one_mem _
  have he : (⟨x,hl⟩ : layer q P) ∈ (axes q P).ker := by rw [axes_ker]; exact hx
  exact (retained_iff q P omitSet hl).mpr (funext fun i =>
    congrFun (MonoidHom.mem_ker.mp he) i.val)

end Passive

end Mixed
end GI.LogSquared.Positions
end

