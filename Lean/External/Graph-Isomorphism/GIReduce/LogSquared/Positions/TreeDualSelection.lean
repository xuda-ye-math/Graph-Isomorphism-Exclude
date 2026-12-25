module

public import GIReduce.LogSquared.Positions.TreeDualSummands

@[expose] public section

/-!
# The original moving space provides all inherited widths simultaneously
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
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    {p : E →* ∀ i, T i} {r : ℕ} [Group.IsPerfect E] [Finite F]
local notation "τ" => σ.comp E.subtype

open Module
variable [DecidableEq I] (D : ∀ i, Lift p (MonoidHom.mulSingle T i))

set_option maxHeartbeats 500000 in
theorem select_atoms (hi : Function.Injective σ) (hz : p.ker ≤ center E)
    (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i)) (hw : inheritedWidth F V ≤ r) :
    (∀ W : Submodule (Family.algebra (active τ)) (moving τ), IsAtom W →
      (∃! i, (onPart (active τ) W).comp (D i).L.subtype ≠ 1) ∧
        r^3 ≤ finrank F (W.restrictScalars F)^4) ∧
    ∃ w : Chosen (active τ) (fun i => (D i).L.subtype) r,
      ∀ {J : Type} [Fintype J] (e : J ↪ I), inheritedWidth F (stationary τ) +
        (∑ j, inheritedWidth F ((w.W (e j)).restrictScalars F)) ≤ inheritedWidth F V := by
  have := restrict_normal σ E
  have hg := axes_generate hz D
  have hb := (space_bits F V).trans (Nat.pow_le_pow_right (by decide) hw)
  have hm := (Nat.card_le_card_of_injective (moving τ).subtype
    (moving τ).subtype_injective).trans hb
  obtain ⟨w⟩ := inherit_exists σ E D hi hg hl hb hz (axes_commute (T := T))
  constructor
  · exact moving_atoms (active τ) D hz hl hm (no_fixed τ)
  refine ⟨w,?_⟩
  intro J _ e
  exact inherited_budget σ E D e w

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

