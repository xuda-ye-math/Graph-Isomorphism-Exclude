module

public import GIReduce.LogSquared.Positions.TreePassiveSolvable
public import GIReduce.LogSquared.Positions.TreePassiveFinish

@[expose] public section

/-!
# Inherit the movement condition on the socle preimage and every smaller subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)

theorem restrict (h : Gap A N t) (L : Subgroup G) :
    Gap (A.onGroup L.subtype) (N.subgroupOf L) t := by
  intro H hH hN hn
  have he := mt (map_eq_bot_iff_of_injective H L.subtype_injective).mp hn
  rw [← amount]
  apply h _ (Group.IsPerfect.map L.subtype) _ he
  rintro _ ⟨v,hv,rfl⟩
  exact hN hv

theorem strict_restrict (h : Gap A ⊤ t) (L : Subgroup G) :
    Gap (A.onGroup L.subtype) ⊤ t :=
  fun H hp _ => restrict A ⊤ t h L H hp (fun _ _ => mem_top _)

theorem change [Finite G] {Q : Type} [Group Q] (π : G →* Q) [Group.IsSolvable π.range]
    (h : Gap A π.ker t) (L : Subgroup G) :
    Gap (A.onGroup L.subtype) ⊤ t ∧ Group.IsSolvable (A.onGroup L.subtype).kernel := by
  have hs := strict_restrict A t (absolute A t π h) L
  exact ⟨hs,kernel_solvable _ t hs⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

