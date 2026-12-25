module

public import GITheory.LogSquared.Classical.Parameters
public import GITheory.LogSquared.Classical.Implement

@[expose] public section

/-!
# The two actions on the chosen weight space

The central product law gives the multiplier on the row operators.
Conjugation by the complement transports these operators exactly.
-/

namespace GI.LogSquared.Classical.Twist.Data.Parameters
open Module Multiplicative

variable {H L U Z K X : Type*} [Group H] [Group L] [AddCommGroup U] [AddCommGroup Z]
    [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {κ : L →* H} (P : Parameters κ U Z) (ρ : H →* (X ≃ₗ[K] X)) (χ : Multiplicative Z →* Kˣ)

omit [FiniteDimensional K X] in
theorem centralizes (g : H) (h : ∀ z, g * P.center z = P.center z * g)
    (z : Multiplicative Z) (x : X) :
    ρ g ((ρ.comp P.center) z x) = (ρ.comp P.center) z (ρ g x) := by
  rw [MonoidHom.comp_apply,← mul_apply_eq_comp,← map_mul,h,map_mul,mul_apply_eq_comp]

abbrev space := weightSpace (ρ.comp P.center) χ

noncomputable def operators : U → (P.space ρ χ ≃ₗ[K] P.space ρ χ) :=
  restrictTo (fun u => ρ (P.row u)) (P.space ρ χ)
    (fun u => weight_stable _ χ _ (P.centralizes ρ _ (P.commute u)))

noncomputable def complement : L →* (P.space ρ χ ≃ₗ[K] P.space ρ χ) :=
  actionOn (ρ.comp κ) (P.space ρ χ)
    (fun l => weight_stable _ χ _ (P.centralizes ρ _ (P.central l)))

theorem operators_act (hχ : χ P.test ≠ 1) :
    (P.data χ hχ).Acts (P.operators ρ χ) := by
  intro u v x
  apply Subtype.ext
  change ρ (P.row u) (ρ (P.row v) x.val) = (χ (ofAdd (P.c u v)) : K) • ρ (P.row (u+v)) x.val
  rw [← mul_apply_eq_comp,← map_mul,P.multiply,map_mul,mul_apply_eq_comp]
  exact (P.operators ρ χ (u+v) x).property _

theorem complement_implements (l : L) :
    Implements (P.operators ρ χ) (P.shift l) (P.complement ρ χ l) := by
  intro u x
  apply Subtype.ext
  change ρ (κ l) (ρ (P.row u) x.val) = ρ (P.row (P.shift l u)) (ρ (κ l) x.val)
  rw [← mul_apply_eq_comp,← map_mul,P.transport,map_mul,mul_apply_eq_comp]

variable [Fintype Z]

theorem project_equivariant (l : L) (x : X) :
    centralMap (ρ.comp P.center) χ (ρ (κ l) x) =
      P.complement ρ χ l (centralMap (ρ.comp P.center) χ x) := by
  apply Subtype.ext
  exact central_commutes _ χ _ (P.centralizes ρ _ (P.central l)) x

end GI.LogSquared.Classical.Twist.Data.Parameters
