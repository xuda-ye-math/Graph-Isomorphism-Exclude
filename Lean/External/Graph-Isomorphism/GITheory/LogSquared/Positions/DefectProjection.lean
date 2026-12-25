module

public import GITheory.LogSquared.Positions.DefectConjugate

@[expose] public section

/-!
# The two complementary projection kernels and the exact commuting subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V)

variable {P Q : Type} [Group P] [Group Q]
    (π : H →* P) (σ : H →* Q) (hi : Function.Injective (π.prod σ))

include hi in
theorem separate : ∀ d ∈ π.ker, ∀ k ∈ σ.ker, Commute d k := by
  intro d hd k hk
  apply hi
  rw [MonoidHom.mem_ker] at hd hk
  simp [MonoidHom.prod_apply,hd,hk]

def corrected := cut ρ π.ker σ.ker (separate π σ hi)

theorem corrected_normal : (corrected ρ π σ hi).Normal :=
  normal ρ π.ker σ.ker (separate π σ hi)

theorem corrected_iff (d : H) :
    d ∈ corrected ρ π σ hi ↔ π d = 1 ∧ ∀ k, σ k = 1 → Exact ρ d k :=
  cut_iff ρ π.ker σ.ker (separate π σ hi) d

include hi in
theorem injective : Function.Injective (π.comp σ.ker.subtype) := by
  intro x y h
  apply Subtype.ext
  apply hi
  exact Prod.ext h ((MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm)

theorem corrected_index [Finite H] [Finite P] :
    (corrected ρ π σ hi).index ≤ Nat.card P ^ 2 := by
  rw [corrected,cut,Subgroup.index_map_subtype,sq]
  refine Nat.mul_le_mul ((index _).trans
    (Nat.card_le_card_of_injective _ (injective π σ hi))) ?_
  rw [Subgroup.index_ker]
  exact Subgroup.card_le_card_group _

end Discrepancy
end GI.LogSquared.Positions
end

