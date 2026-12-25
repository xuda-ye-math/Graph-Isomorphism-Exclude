module

public import GIReduce.LogSquared.Positions.TreeLocalCut

@[expose] public section

/-! # Bound supported enumeration before filtering by the normal join -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.LocalGap

open Subgroup
variable {G I Q : Type} [Group G] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named G I) (π : G →* Q) (f : ∀ i, G →* T i)

variable (t : ℕ) (B : Finset I)

theorem embeds (h : Labels A π f) :
    Function.Injective (fun g : supported π f B => fun i : B => f i.val g.val) := by
  intro x y e
  have hx := (supported_iff π f B _).mp x.property
  have hy := (supported_iff π f B _).mp y.property
  apply Subtype.ext
  refine joint A π f h _ _ (fun i => ?_) (hx.1.trans hy.1.symm)
  by_cases hi : i ∈ B
  · exact congrFun e ⟨i,hi⟩
  exact (hx.2 i hi).trans (hy.2 i hi).symm

variable [∀ i, Finite (T i)] {e : ℕ} (bound : ∀ i, Nat.card (T i) ≤ 2^e)
    (h : Labels A π f) (hb : B.card ≤ 4*t)

include h hb bound in
theorem supportedSize : Nat.card (supported π f B) ≤ 2^(4*t*e) := by
  refine (Nat.card_le_card_of_injective _ (embeds A π f B h)).trans ?_
  rw [Nat.card_pi]
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ => bound i.val)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul,Nat.mul_comm e]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right e hb)

end GI.LogSquared.Positions.Mixed.Passive.LocalGap
end
