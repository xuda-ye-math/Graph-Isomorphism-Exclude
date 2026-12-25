module

public import GIReduce.LogSquared.Positions.TreePassiveJoin

@[expose] public section

/-!
# Only perfect groups fixing the passive positions must satisfy the strict gap
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

def Gap : Prop :=
  ∀ H : Subgroup G, Group.IsPerfect H → H ≤ N → H ≠ ⊥ → 4*t < A.movement H

theorem gap_on (J : Subgroup G)
    (hn : Group.IsNilpotent (join A N t ⊓ J : Subgroup G)) :
    Gap (A.onGroup J.subtype) (N.subgroupOf J) t := by
  intro H hH hN hne
  by_contra! hm
  have hi : H.map J.subtype ≤ N := by
    rintro _ ⟨v,hv,rfl⟩
    exact hN hv
  have he : A.eligible t (H.map J.subtype) :=
    ⟨Group.IsPerfect.map _,(amount A J.subtype H).le.trans hm⟩
  have hl : H.map J.subtype ≤ join A N t ⊓ J := by
    refine le_inf (contains A N t _ hi he) ?_
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have _ := Group.isSolvable_of_isSolvable_injective (inclusion_injective hl)
  have _ : Nontrivial (H.map J.subtype) :=
    (H.map J.subtype).nontrivial_iff_ne_bot.mpr
      (mt (map_eq_bot_iff_of_injective H J.subtype_injective).mp hne)
  have _ := he.1
  exact Group.IsPerfect.not_isSolvable (H.map J.subtype) inferInstance

theorem gap_exists [N.Normal] [Finite G] :
    ∃ J : Subgroup G, join A N t ⊔ J = ⊤ ∧ Gap (A.onGroup J.subtype) (N.subgroupOf J) t := by
  obtain ⟨J,he,hn⟩ := GI.Supplement.exists_supplement (join A N t)
  exact ⟨J,(sup_comm _ _).trans he,gap_on A N t J hn⟩

theorem strict_iff (J : Subgroup G) :
    Batch.Strict A t J ↔ Gap (A.onGroup J.subtype) ⊤ t :=
  ⟨fun h H hp _ => h H hp,fun h H hp => h H hp le_top⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

