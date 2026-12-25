module

public import GIReduce.LogSquared.Positions.TreeResidualRun

@[expose] public section

/-!
# Compute the perfect join directly on the kernel of the passive action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

/-- Work inside the kernel, retaining its faithful label domain even when
the active matrices have a nontrivial common kernel. -/
def join : Subgroup G := ((A.onGroup N.subtype).core t).map N.subtype

theorem amount {H : Type} [Group H] (f : H →* G) (Y : Subgroup H) :
    A.movement (Y.map f) = (A.onGroup f).movement Y := by
  simp only [Named.movement, Movement.along]
  rfl

theorem contains (Y : Subgroup G) (hy : Y ≤ N) (he : A.eligible t Y) :
    Y ≤ join A N t := by
  have _ := he.1
  have hm : (A.onGroup N.subtype).movement (Y.subgroupOf N) ≤ 4*t := by
    rw [← amount, subgroupOf_map_subtype, inf_eq_left.mpr hy]
    exact he.2
  have hi := (A.onGroup N.subtype).into_core
    (Y := Y.subgroupOf N) ⟨Movement.perfect_inside N hy,hm⟩
  have hv := map_mono (f := N.subtype) hi
  rwa [subgroupOf_map_subtype,inf_eq_left.mpr hy] at hv

theorem join_le {K : Subgroup G} :
    join A N t ≤ K ↔ ∀ Y : Subgroup G, Y ≤ N → A.eligible t Y → Y ≤ K := by
  refine ⟨fun h Y hy he => (contains A N t Y hy he).trans h, fun h => ?_⟩
  refine map_le_iff_le_comap.mpr ?_
  refine iSup_le fun Y => iSup_le fun he => ?_
  have _ := he.1
  apply map_le_iff_le_comap.mp
  refine h _ ?_ ⟨Group.IsPerfect.map _,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  rw [amount]
  exact he.2

instance normal [N.Normal] : (join A N t).Normal where
  conj_mem x hx g := by
    suffices join A N t ≤ (join A N t).comap (MulAut.conj g).toMonoidHom from this hx
    apply (join_le A N t).mpr
    intro Y hy he
    have _ := he.1
    apply map_le_iff_le_comap.mp
    refine contains _ _ _ _ ?_ ⟨Group.IsPerfect.map _,?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      exact Subgroup.Normal.conj_mem v (hy hv) g
    rw [A.movement_conj]
    exact he.2

end Passive

end Mixed
end GI.LogSquared.Positions
end

