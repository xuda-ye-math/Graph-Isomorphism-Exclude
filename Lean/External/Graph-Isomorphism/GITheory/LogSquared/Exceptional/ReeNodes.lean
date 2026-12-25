module

public import GITheory.LogSquared.Exceptional.Signed
public import GITheory.Group.Height.Outer.Wilson.Solvable

@[expose] public section

/-!
# Two wall tests in the dihedral large Ree action
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

namespace Ree
open GI.Wilson
variable {F : Type} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}
    (hτ : Twist τ) (hq : 4 ≤ Nat.card F)

omit [Finite F] in
theorem descent : Descent (datum hτ) := by
  intro n hn
  have h0 : (rootPerm τ n 0).val < 8 := hn ⟨0,Or.inl rfl⟩
  have h7 : (rootPerm τ n 7).val < 8 := hn ⟨7,Or.inr rfl⟩
  obtain ⟨g,hg,k,rfl | rfl⟩ := N_normal_form hτ n
  · rw [map_mul,rootPerm_H τ g hg,one_mul,map_pow,rootPerm_turnN] at h0 h7
    have he : ∀ j : Fin 8, ((turnPerm ^ j.val) 0).val < 8 →
        ((turnPerm ^ j.val) 7).val < 8 → j = 0 := by decide
    rw [he k h0 h7,Fin.val_zero,pow_zero,mul_one]
    exact hg
  rw [map_mul,rootPerm_H τ g hg,one_mul,map_mul,rootPerm_rhoN,map_pow,rootPerm_turnN] at h0 h7
  have he : ∀ j : Fin 8, ((rhoPerm * turnPerm ^ j.val) 0).val < 8 →
      ((rhoPerm * turnPerm ^ j.val) 7).val < 8 → False := by decide
  exact (he k h0 h7).elim

omit [Finite F] in
theorem small : Nat.card (datum hτ).simple ≤ 4 := by
  let f : (datum hτ).simple → Fin 2 := fun i => if i.val = 0 then 0 else 1
  have hi : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rcases datum_simple hτ i with hi|hi <;> rcases datum_simple hτ j with hj|hj <;>
      simp [f,hi,hj] at h ⊢
  exact (Nat.card_le_card_of_injective f hi).trans (by rw [Nat.card_fin]; decide)

include hq in
theorem injective : Function.Injective (datum hτ).X := by
  intro i j he
  have hs : i.val < 8 ↔ j.val < 8 := by
    constructor
    · intro hi
      exact (datum hτ).positive_of_le (datum_separated hτ) (he ▸ (datum hτ).X_le_U hi)
    intro hj
    exact (datum hτ).positive_of_le (datum_separated hτ) (he.symm ▸ (datum hτ).X_le_U hj)
  by_contra hn
  obtain ⟨t,hi,hj⟩ := distinct_character hτ hq i j hs hn
  change X hτ i = X hτ j at he
  exact hj (((rootData hτ).fixes_one_iff j t).mp
    ((rootData hτ).fixes i t hi (he.symm ▸ (rootData hτ).x_mem j 1 0)))

end Ree

end GI.LogSquared.Exceptional
end

