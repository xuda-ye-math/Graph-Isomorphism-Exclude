module

public import GIReduce.LogSquared.Positions.TreeDualSoclePermutation

@[expose] public section

/-!
# An alternating component never crosses the large-order threshold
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
open Function Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] (hi : Injective σ)

variable [Finite F] [Finite G] {r : ℕ} (hw : inheritedWidth F V ≤ r)
    {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)] [Finite Q] [Group.IsSolvable q.ker]
    (hr : RadicalFree Q) (main : CFSG)

open GI.Abelian.Heavy GI.LogSquared.Models

attribute [local instance] alone_finite

theorem letter_room {d a : ℕ} (h : fitsHigh r (54*d)) (ha : a ≤ d*r) :
    54 * Nat.clog 2 (r+2) * (a/5) ≤ sectionBits r := by
  apply le_trans _ h
  calc
    _ ≤ 54 * Nat.clog 2 (r+2)^2 * (d*r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
        ((Nat.div_le_self _ _).trans ha)
    _ = _ := by ring

include hi hw hq hr main in
theorem small_letters (h : fitsHigh r lettersCost) (i : Index P)
    (ha : Simple.NaturalAlternating (simpleType P i)) : i ∈ discard P (sectionBits r) := by
  obtain ⟨a,ha,⟨e⟩⟩ := ha
  have hf : 5 ≤ a := by omega
  have hh : ∀ j, (alone σ).width j ≤ r := fun _ => hw
  have ho := simple_order q hq P (alone σ) 0 (alone_gap σ hi) hh hr i
  have he := Nat.card_congr e.toEquiv
  rw [he] at ho
  let _ : Module.Finite F V := Module.Finite.of_finite
  have hl := Movement.letter_degree main hf
    ((IsSection.of_maps σ hi q hq).trans
      (IsSection.of_maps (component P i) (component_injective P i) e.toMonoidHom e.surjective))
  rw [discarded,he]
  refine (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (letter_price hf ho).trans (letter_room (d := 9*RankLayer.exponent) h
    (hl.trans (Nat.mul_le_mul_left _ (dim_le_width hw))))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

