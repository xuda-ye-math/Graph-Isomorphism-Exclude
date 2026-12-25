module

public import GIReduce.LogSquared.Positions.TreeCutReady
public import GITheory.Group.Simple.Minimal

@[expose] public section

/-!
# The unique minimal normal subgroup for a faithful nonprincipal cocycle
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

open GI.Vector.Affine
variable [Finite G] [Finite V] (hs : E.linear.Simple) (hn : ¬ Principal E.linear E.delta)

omit [Finite G] in
theorem restrict_tests (A B : Subgroup G) [A.Normal]
    (ha : NoFixed E.linear A) [Finite A]
    (hc : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hb : Semisimple E.linear B)
    (h0 : NoFixed E.linear B) : Principal E.linear E.delta := by
  apply GI.Vector.Affine.normal E.linear E.delta E.law A ha
  apply commuting E.law _ hb h0
  intro a ha b hb
  have h := (hc a ha b hb).eq
  exact ⟨fun v => by rw [← E.linear.act_mul,← E.linear.act_mul,h],congrArg _ h⟩

variable (faithful : Function.Injective E.linear.left)

omit [Finite V] [Finite G] in
include faithful in
theorem active_normal {A : Subgroup G} (ha : A ≠ ⊥) : ¬ Kills E.linear A := by
  intro k
  apply ha
  apply bot_unique
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply faithful
  rw [map_one]
  exact (E.linear.left_eq_one g).mpr (k g hg)

include hs hn faithful in
theorem unique_minimal :
    ∃ M : Subgroup G, ∃ _ : M.Normal,
      MinimalNormal M ∧ ¬ IsMulCommutative M ∧ ¬ PrincipalOn E.linear E.delta M ∧
      ∀ N : Subgroup G, ∀ _ : N.Normal, MinimalNormal N → N = M := by
  have htop : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    apply hn
    refine ⟨0,fun g => ?_⟩
    have hg := Subgroup.mem_bot.mp (h.le (Subgroup.mem_top g))
    rw [hg,map_zero,sub_zero,E.linear.cocycle_one _ E.law]
  obtain ⟨M,hM,_,hm⟩ := exists_minimalNormal ⊤ htop
  have hz := noFixed hs (active_normal E faithful hm.nontrivial)
  refine ⟨M,hM,hm,?_,fun h => hn (GI.Vector.Affine.normal _ _ E.law M hz h),?_⟩
  · intro hc
    apply hn (restrict_tests E M M hz _ (semisimple_normal hs M) hz)
    intro a ha b hb
    exact congrArg Subtype.val (isMulCommutative_iff.mp hc (⟨a,ha⟩ : M) ⟨b,hb⟩)
  intro N hN hne
  by_contra he
  have h0 := noFixed hs (active_normal E faithful hne.nontrivial)
  apply hn (restrict_tests E M N hz _ (semisimple_normal hs N) h0)
  intro a ha b hb
  exact Subgroup.mem_centralizer_iff.mp (hne.distinct_centralize hm he hb) a ha

end Cut

end Mixed
end GI.LogSquared.Positions
end

