module

public import GIReduce.LogSquared.Positions.TreeDualSocleSmall

@[expose] public section

/-!
# The quotient above the terminal large lift has only small simple sections
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.Abelian.Heavy
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] (b : ℕ)

variable (B : Subgroup G) [B.Normal] (m : ℕ)

theorem last_normal : (Terminal.last B m).Normal := by
  unfold Terminal.last
  induction m with
  | zero =>
    rw [Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]
    infer_instance
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator]
    exact @Subgroup.commutator_normal _ _ _ _ ih ih

theorem small_last [hn : (Terminal.last B m).Normal] (h : Small b (G ⧸ B)) :
    Small b (G ⧸ Terminal.last B m) := by
  apply small_below B _ (Terminal.last_le B m) h
  have : Group.IsSolvable (B ⧸ (Terminal.last B m).subgroupOf B) := by
    refine ⟨m,?_⟩
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _),Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
    exact fun x hx => ⟨x,hx,rfl⟩
  exact Small.of_solvable

theorem small_pull [hn : (Passive.retained q P (discard P b)).Normal]
    [Finite G] (hi : (layer q P).index ≤ 2^b) :
    Small b (G ⧸ Passive.retained q P (discard P b)) := by
  have := layer_normal q P
  apply small_below (layer q P) _ (retained_le q P _)
  · exact Small.of_order hi
  apply small_mod_kernel (omitted q P (discard P b))
  · exact Small.pi (fun i => Small.of_order ((discarded P b _).mp i.property))
  exact comap_map_eq_self_of_injective (layer q P).subtype_injective _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

