module

public import GIReduce.LogSquared.Positions.TreeDualQuotient

@[expose] public section

/-!
# Install the inherited summands in one ambient position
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

variable {I Q : Type} [Group Q] {p : E →* Q} {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] {f : ∀ i, T i →* Q} (D : ∀ i, Lift p (f i)) {r : ℕ}

local notation "τ" => σ.comp E.subtype

open Module
variable [Finite G] [Finite V] [IsSemisimpleModule (Family.algebra σ) V]

theorem inherit_exists [Fintype I] [∀ i, Group.IsPerfect (T i)] (hi : Function.Injective σ)
    (hg : (⨆ i, (D i).L) = ⊤) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hw : Nat.card V ≤ 2^r) (hz : p.ker ≤ center E)
    (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x) :
    Nonempty (Chosen (active τ) (fun i => (D i).L.subtype) r) := by
  have := restrict_normal σ E
  have := active_semisimple τ
  have hi' := active_faithful τ (hi.comp E.subtype_injective)
  refine choose_exists (active τ) (fun i => (D i).L.subtype) (by simpa using hg) (lift_floor D hl)
    (no_fixed τ) ((Nat.card_le_card_of_injective (moving τ).subtype
      (moving τ).subtype_injective).trans hw) ?_ ?_
  · intro i j hn a b
    have he := (D i).commute (D j) hz (hc i j hn)
    exact (mem_centralizer_iff.mp (he a.property) b.val b.property).symm
  intro i he
  have := (D i).onto.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (1 : (D i).L)
  exact hx ((D i).L.subtype_injective (hi' ((DFunLike.congr_fun he x).trans
    (map_one ((active τ).comp (D i).L.subtype)).symm)))

omit [Finite G] [∀ i, IsSimpleGroup (T i)] in
theorem inherited_budget {J : Type} [Fintype J] (e : J ↪ I)
    (w : Chosen (active τ) (fun i => (D i).L.subtype) r) :
    finrank F (stationary τ) * Nat.clog 2 (Nat.card F) +
      (∑ j, finrank F ((w.W (e j)).restrictScalars F) * Nat.clog 2 (Nat.card F)) ≤
      finrank F V * Nat.clog 2 (Nat.card F) := by
  refine (Nat.add_le_add_left (width_budget (active τ) w.W (w.independent _ _) e) _).trans ?_
  rw [← Nat.add_mul,parts_rank σ E]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

