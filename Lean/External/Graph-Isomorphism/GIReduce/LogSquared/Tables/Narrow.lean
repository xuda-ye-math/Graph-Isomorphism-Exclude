module

public import GIReduce.LogSquared.Tables.Power

@[expose] public section

/-!
# Eliminating all further refinements for small simple factors

The number of children can never exceed the order of the pure
simple image. It is also bounded independently by the row count.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

variable (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (a : (F.tags ρ j).Index)

include h ha in
theorem width_order : F.width ρ a ≤ Nat.card T := by
  by_cases hn : 1 < F.width ρ a
  · obtain ⟨e⟩ := F.equivalent ρ a (F.genuine ρ h ha) hn
    obtain ⟨u⟩ := h.same (slot (F.mark ρ a))
    let α := onRows (F.localAction ρ a) (F.designated ρ a)
    have ht : α.Transitive := F.designated_transitive ρ a
    have hl := Nat.card_le_card_of_surjective (α.act (F.first ρ a)) (ht (F.first ρ a))
    rw [Nat.card_fin] at hl
    exact hl.trans_eq (Nat.card_congr (u.trans e).symm.toEquiv)
  exact (Nat.le_of_not_gt hn).trans Nat.card_pos

def cheapTrees {B E : ℕ} (small : min n (Nat.card T) ≤ B) : F.LargeTrees ρ B E := by
  intro j _ a he
  have hw := le_min (F.width_le ρ a) (F.width_order ρ h ha a)
  exact False.elim ((hw.trans small).not_gt he)

end Parts
end Flags
end GI.LogSquared.Star
