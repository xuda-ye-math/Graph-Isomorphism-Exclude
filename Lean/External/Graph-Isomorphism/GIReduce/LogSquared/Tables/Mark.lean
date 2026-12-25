module

public import GIReduce.LogSquared.Tables.CardTest
public import GITheory.LogSquared.Polar.Budget

@[expose] public section

/-!
# Marking a subspace by a tuple in the auxiliary action
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open Module GI.Tables GI.LogSquared.Polar
variable {F T V : Type} [Field F] [Group T] [AddCommGroup V] [Module F V]
    {n m k B E r l t : ℕ}
    (ρ : T →* V ≃ₗ[F] V)

def aux : RightAction T V where
  act v g := ρ g⁻¹ v
  act_one v := by rw [inv_one,map_one]; rfl
  act_mul v g h := by rw [mul_inv_rev,map_mul,mul_apply_eq_comp]

theorem aux_fixed (x : V) (g : T) : (aux ρ).act x g = x ↔ ρ g x = x := by
  change ρ g⁻¹ x = x ↔ _
  rw [← (ρ g).injective.eq_iff (a := ρ g⁻¹ x),← mul_apply_eq_comp,← map_mul,
    mul_inv_cancel,map_one]
  exact eq_comm

variable [FiniteDimensional F V] [DecidableEq V] (U : Submodule F V)

theorem mark :
    ∃ xs : List V, xs.length ≤ finrank F V ∧
      ∀ g : T, g ∈ (fixed (aux ρ) xs).group ↔ ∀ x ∈ U, ρ g x = x := by
  let b := Module.finBasis F U
  let xs := List.ofFn fun i => (b i).val
  refine ⟨xs,by rw [List.length_ofFn]; exact U.finrank_le,fun g => ?_⟩
  rw [fixed_iff]
  simp only [aux_fixed]
  constructor
  · intro h x hx
    have he : (ρ g).toLinearMap.comp U.subtype = U.subtype := by
      apply b.ext
      intro j
      exact h _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact DFunLike.congr_fun he (⟨x,hx⟩ : U)
  intro h x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact h _ (b j).property

end GI.LogSquared.Star.Residual
