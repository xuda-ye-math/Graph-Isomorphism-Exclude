module

public import GIReduce.LogSquared.Positions.TreeLocalSupport

@[expose] public section

/-! # Bound every local normalizer index by the active label budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.LocalGap

open Subgroup
variable {G I Q : Type} [Group G] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named G I) (π : G →* Q) (f : ∀ i, G →* T i)

variable [Fintype I] (t : ℕ) (B : Finset I)

variable [∀ i, Finite (T i)] {e : ℕ} (bound : ∀ i, Nat.card (T i) ≤ 2^e)
    (h : Labels A π f) (hb : B.card ≤ 4*t)

include h hb bound in
theorem size : Nat.card (part A π f t B) ≤ 2^(4*t*e) := by
  let _ := Finite.of_injective _ (embeds A π f B h)
  exact (card_le_of_le (show part A π f t B ≤ supported π f B from inf_le_right)).trans
      (supportedSize A π f t B bound h hb)

include h hb bound in
theorem price [Finite G] (J L : Subgroup G) (hl : L ≤ J)
    (hs : L ⊔ part A π f t B = J ⊔ part A π f t B) :
    L.relIndex J ≤ 2^(4*t*e) :=
  (index hl hs).trans (size A π f t B bound h hb)

end GI.LogSquared.Positions.Mixed.Passive.LocalGap
end
