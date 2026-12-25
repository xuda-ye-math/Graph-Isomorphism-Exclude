module

public import GITheory.Group.Wilson.Action.Torus.Scale
public import GITheory.Group.Wilson.Action.Torus.Weyl

@[expose] public section

/-!
# Torus action on all relative root groups

Transport the two simple characters by inverse turns. This also
identifies the character of the second layer in every short group.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem shifted_torus (hτ : Twist τ) (k : ℕ) (a b : Fˣ) :
    (turn F ^ k)⁻¹ * torus τ a b * turn F ^ k =
        torus τ (shifted τ k a b).1 (shifted τ k a b).2 := by
  induction k generalizing a b with
  | zero => simp [shifted]
  | succ k ih =>
    have he : (turn F)⁻¹ * torus τ a b * turn F = torus τ (image τ a / b) a := by
      change (sigma F)⁻¹ * (rho F)⁻¹ * torus τ a b * (rho F * sigma F) = _
      have hr : (rho F)⁻¹ * torus τ a b * rho F = torus τ a (image τ a / b) :=
        rho_torus hτ a b
      rw [← mul_assoc _ (rho F) (sigma F),mul_assoc _ _ (torus τ a b),
        mul_assoc _ _ (rho F),hr]
      exact sigma_torus τ _ _
    rw [pow_succ',mul_inv_rev,← mul_assoc _ (turn F),mul_assoc _ _ (torus τ a b),
      mul_assoc _ _ (turn F),he,shifted]
    exact ih _ _

theorem torus_spin (hτ : Twist τ) (k : ℕ) (a b : Fˣ) (g : Ambient F) :
    torus τ a b * spin F k g * (torus τ a b)⁻¹ =
      spin F k (torus τ (shifted τ k a b).1 (shifted τ k a b).2 * g *
        (torus τ (shifted τ k a b).1 (shifted τ k a b).2)⁻¹) := by
  rw [← shifted_torus hτ]
  simp [spin,mul_assoc]

theorem scale_rootElt (hτ : Twist τ) (i : Fin 16) (a b : Fˣ) (x y : F) :
    torus τ a b * rootElt hτ i x y * (torus τ a b)⁻¹ =
      rootElt hτ i ((charAt τ i a b).val * x)
        ((charAt τ i a b).val * τ (charAt τ i a b).val * y) := by
  rw [rootElt,torus_spin hτ,rootElt]
  unfold charAt
  split
  · rw [scale_short hτ]
  rw [scale_long]

theorem H_normalizes_X (hτ : Twist τ) (i : Fin 16) :
    H τ ≤ Subgroup.normalizer (X hτ i : Set (group τ)) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro d hd g hg
  obtain ⟨a,b,he⟩ := (mem_H τ _).mp hd
  obtain ⟨x,y,hx⟩ := (mem_X hτ i _).mp hg
  apply (mem_X hτ i _).mpr
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,← he,← hx,scale_rootElt hτ]
  exact ⟨_,_,rfl⟩

end GI.Wilson
