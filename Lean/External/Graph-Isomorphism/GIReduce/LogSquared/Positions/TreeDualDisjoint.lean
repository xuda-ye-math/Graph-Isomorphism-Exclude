module

public import GIReduce.LogSquared.Positions.TreeDualGenerate

@[expose] public section

/-!
# The split with a small quotient and a perfect central cover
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

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) (E : Subgroup G) [E.Normal]

variable [Finite V] [Finite G] [IsSemisimpleModule (Family.algebra σ) V]
    {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] [∀ i, Finite (T i)]
    {p : E →* ∀ i, T i} {r : ℕ} [Group.IsPerfect E] [Finite F]
local notation "τ" => σ.comp E.subtype

theorem disjoint_cost (main : CFSG) (hi : Function.Injective σ)
    (ho : Function.Surjective p) (hz : p.ker ≤ center E)
    (hs : Small (sectionBits r) (G ⧸ E)) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hr : 0 < r) (hw : inheritedWidth F V ≤ r) :
    IsCompl (stationary τ) (moving τ) ∧
    inheritedWidth F (stationary τ) + inheritedWidth F (moving τ) = inheritedWidth F V ∧
    Small (sectionBits r) (quiet σ E).range ∧
    E ≤ innerPreimage σ E ∧ (innerPreimage σ E).Normal ∧
    Nat.clog 2 (Nat.card (quiet σ E).range) ≤
      smallRate * (eighth r)^7 * inheritedWidth F (stationary τ) ∧
    r.sqrt * Nat.clog 2 ((innerPreimage σ E).index * Nat.card (center E)) ≤
      2 * ((2 + outerRate outerExponent) * inheritedWidth F (moving τ)) := by
  classical
  have := restrict_normal σ E
  let D := fun i => Classical.choice (axes_exist ho i)
  have hg := axes_generate hz D
  refine ⟨split τ,?_,quiet_small σ E hs,le_inner σ E,inferInstance,
    quiet_order σ E main hr hs hw,cost_bits (local_bound σ E D main hi ho hz hg hl
      (axes_commute (T := T)) hr hw)⟩
  unfold inheritedWidth
  rw [← Nat.add_mul,parts_rank σ E]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

