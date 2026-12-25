module

public import GITheory.Group.Wilson.Weyl
public import GITheory.Group.Wilson.Torus
public import GITheory.Group.Wilson.Short

@[expose] public section

/-!
# The concrete generated large Ree model

The generating data consist of the two Weyl involutions, the short
and long elements at parameter one, and the two-parameter torus.
For the order estimate we will only need the long element, the
second involution and the one-parameter diagonal.
-/

namespace GI.Wilson

open Point
variable {F : Type*} [Field F] [CharP F 2] (τ : F ≃+* F)

def group : Subgroup (Ambient F) :=
  Subgroup.closure {g | g = rho F ∨ g = sigma F ∨ g = short F ∨ g = long τ 1 ∨
    ∃ a b, g = torus τ a b}

theorem rho_mem : rho F ∈ group τ := Subgroup.subset_closure (Or.inl rfl)

theorem sigma_mem : sigma F ∈ group τ := Subgroup.subset_closure (Or.inr (Or.inl rfl))

theorem short_mem : short F ∈ group τ :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))

theorem one_mem : long τ 1 ∈ group τ :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem torus_mem (a b : Fˣ) : torus τ a b ∈ group τ :=
  Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr ⟨a,b,rfl⟩))))

theorem long_zero : long τ 0 = 1 := LinearEquiv.ext (shear_zero τ)

theorem weyl (c : Fˣ) :
    torus τ c c⁻¹ * sigma F = torus τ (c^2) (c^2)⁻¹ * sigma F * torus τ c c⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext i
  change (weight τ c c⁻¹ i : F) * swap x i =
    (weight τ (c^2) (c^2)⁻¹ i : F) * swap (torus τ c c⁻¹ x) i
  cases i <;> simp [weight,image_apply,swap,second,torus_apply] <;> field_simp

variable [Finite F]

theorem square_surjective (a : Fˣ) : ∃ c : Fˣ, c^2 = a := by
  obtain ⟨c,hc⟩ := (iterateFrobeniusEquiv F 2 1).surjective a
  rw [iterateFrobeniusEquiv_def,pow_one] at hc
  have hn : c ≠ 0 := fun he => a.ne_zero (by simpa [he] using hc.symm)
  exact ⟨Units.mk0 c hn,Units.ext hc⟩

theorem long_mem (u : F) : long τ u ∈ group τ := by
  by_cases hu : u = 0
  · rw [hu,long_zero]; exact (group τ).one_mem
  obtain ⟨c,hc⟩ := square_surjective (Units.mk0 u hu)
  have he := scale τ c 1
  rw [mul_one,← Units.val_pow_eq_pow_val,hc,Units.val_mk0] at he
  rw [← mul_inv_eq_iff_eq_mul.mpr he]
  exact (group τ).mul_mem ((group τ).mul_mem (torus_mem _ _ _) (one_mem _))
    ((group τ).inv_mem (torus_mem _ _ _))

open scoped commutatorElement

theorem diagonal_derived (u : Fˣ) :
    torus τ u u⁻¹ ∈ ⁅group τ,group τ⁆ := by
  obtain ⟨c,rfl⟩ := square_surjective u
  have he : ⁅torus τ c c⁻¹,sigma F⁆ = torus τ (c^2) (c^2)⁻¹ := by
    rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,weyl]
  exact he ▸ Subgroup.commutator_mem_commutator (torus_mem _ _ _) (sigma_mem _)

theorem long_derived (hf : 4 ≤ Nat.card F) (u : F) : long τ u ∈ ⁅group τ,group τ⁆ := by
  obtain ⟨c,hc⟩ := Chevalley.Root.sq_ne hf
  exact Chevalley.additive_commutator _ (long_mem τ) (long_add τ) hc
    (torus_mem τ c c⁻¹) (scale τ c) u

end GI.Wilson
