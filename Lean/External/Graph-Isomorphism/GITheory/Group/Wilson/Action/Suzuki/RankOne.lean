module

public import GITheory.Group.Wilson.Action.Suzuki.Generators

@[expose] public section

/-!
# The short rank-one factorization in the large Ree group

The matrix identity on the Suzuki module lifts through the four copies
of the natural action and its action on the alternating form.  Choosing
a zero first parameter realizes every nonzero norm, hence every element
of the short one-parameter torus.
-/

namespace GI.Wilson

open ShortCell Suzuki.Bruhat

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem short_factorization (hτ : Twist τ) (u v : F) (n : Fˣ) (hn : n.val = N τ u v) :
    rho F * swift hτ u v * (rho F)⁻¹ =
      swift hτ (M τ u v / N τ u v) (v / τ (N τ u v)) * rho F * torus τ 1 n *
        swift hτ (v / N τ u v) (u / N τ u v) := by
  have hN : N τ u v ≠ 0 := hn ▸ n.ne_zero
  let c := Units.mk0 (τ (N τ u v) / N τ u v)
    (div_ne_zero ((map_ne_zero_iff τ τ.injective).mpr hN) hN)
  have hd : Acts (torus τ 1 n) (Suzuki.D τ c) :=
    ShortCell.diagonal (by rw [hn]; rfl) ((torus_value hτ hN).trans hn.symm)
  have hr : Acts (rho F)⁻¹ (Suzuki.T F) := by
    rw [show (rho F)⁻¹ = rho F from LinearEquiv.ext fun _ => rfl]
    exact reversal
  have hl := (reversal.mul (translation hτ u v)).mul hr
  have hm := (((translation hτ (M τ u v / N τ u v) (v / τ (N τ u v))).mul reversal).mul hd).mul
    (translation hτ (v / N τ u v) (u / N τ u v))
  rw [← Matrix.mul_assoc,Suzuki.bruhat_explicit hτ hN (c := c) rfl] at hl
  simp only [Matrix.mul_assoc] at hl
  exact hl.eq hm

theorem short_rank_one (hτ : Twist τ) (u v : F) (hu : swift hτ u v ≠ 1) :
    ∃ a b c d : F, ∃ e f : Fˣ, rho F * swift hτ u v * (rho F)⁻¹ =
      swift hτ a b * rho F * torus τ e f * swift hτ c d := by
  have hn := nonzero hτ (a := u) (b := v) (by
    rintro ⟨rfl,rfl⟩
    exact hu (swift_zero hτ))
  exact ⟨_,_,_,_,1,Units.mk0 _ hn,short_factorization hτ u v _ rfl⟩

namespace ShortCell

def pair (hτ : Twist τ) : Subgroup (Ambient F) :=
  Subgroup.closure {g : Ambient F | (∃ u v, g = swift hτ u v) ∨
    ∃ u v, g = rho F * swift hτ u v * (rho F)⁻¹}

theorem middle_mem (hτ : Twist τ) (n : Fˣ) : rho F * torus τ 1 n ∈ pair hτ := by
  let v := τ.symm n.val
  have hv : n.val = N τ 0 v := by simp [N,v]
  have hs (a b : F) : swift hτ a b ∈ pair hτ :=
    Subgroup.subset_closure (Or.inl ⟨a,b,rfl⟩)
  have hp : rho F * swift hτ 0 v * (rho F)⁻¹ ∈ pair hτ :=
    Subgroup.subset_closure (Or.inr ⟨0,v,rfl⟩)
  rw [short_factorization hτ 0 v n hv] at hp
  have h₁ := (pair hτ).mul_mem hp ((pair hτ).inv_mem (hs (v / N τ 0 v) (0 / N τ 0 v)))
  rw [mul_inv_cancel_right] at h₁
  have h₂ := (pair hτ).mul_mem
    ((pair hτ).inv_mem (hs (M τ 0 v / N τ 0 v) (v / τ (N τ 0 v)))) h₁
  rwa [← mul_assoc,inv_mul_cancel_left] at h₂

end ShortCell

theorem rho_generate (hτ : Twist τ) :
    rho F ∈ Subgroup.closure {g : Ambient F | (∃ u v, g = swift hτ u v) ∨
      ∃ u v, g = rho F * swift hτ u v * (rho F)⁻¹} := by
  have h : torus τ 1 1 = 1 := by
    apply LinearEquiv.ext
    intro x
    funext i
    change torus τ 1 1 x i = x i
    cases i <;> simp [torus_apply,weight,image_apply]
  have hm := middle_mem hτ 1
  rw [h,mul_one] at hm
  exact hm

theorem short_torus_generate (hτ : Twist τ) (t : Fˣ) :
    torus τ 1 t ∈ Subgroup.closure {g : Ambient F | (∃ u v, g = swift hτ u v) ∨
      ∃ u v, g = rho F * swift hτ u v * (rho F)⁻¹} := by
  have hr : rho F ∈ pair hτ := rho_generate hτ
  have h := (pair hτ).mul_mem ((pair hτ).inv_mem hr) (middle_mem hτ t)
  rw [inv_mul_cancel_left] at h
  exact h

end GI.Wilson
