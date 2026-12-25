module

public import GIReduce.LogSquared.Positions.TreeDualIndex

@[expose] public section

/-!
# Separate the index and the center from the prices of the outer actions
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
    {p : E →* ∀ i, T i} {f : ∀ i, T i →* ∀ j, T j} (D : ∀ i, Lift p (f i)) {r : ℕ}
local notation "τ" => σ.comp E.subtype

theorem removal (hi : Function.Injective σ) (ho : Function.Surjective p) (hz : p.ker ≤ center E)
    (hg : (⨆ i, (D i).L) = ⊤) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hw : Nat.card V ≤ 2^r) :
    (innerPreimage σ E).index ^ r.sqrt ≤ Nat.card (moving τ) * outerPrice T ^ r.sqrt ∧
    Nat.card (center E)^r.sqrt ≤ Nat.card (moving τ) := by
  have := restrict_normal σ E
  have := active_semisimple τ
  have := lifts_perfect D hg
  have hi' := active_faithful τ (hi.comp E.subtype_injective)
  have hw' := (Nat.card_le_card_of_injective (moving τ).subtype
    (moving τ).subtype_injective).trans hw
  obtain ⟨hz',hc⟩ := lift_cost D (active τ) hg hl (no_fixed τ) hw' hi'
  have ht : Function.Injective ((loud σ E).domRestrict E) := by rwa [loud_restrict]
  have ha := inner_index E (loud σ E) ht (auto_count p ho hz)
  rw [← MonoidHom.domRestrict_range,loud_restrict] at ha
  rw [innerPreimage,← MonoidHom.domRestrict_range,loud_restrict]
  refine ⟨(Nat.pow_le_pow_left ha _).trans ?_,hz'⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ hc

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

