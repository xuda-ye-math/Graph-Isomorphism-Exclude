module

public import GIReduce.LogSquared.Positions.TreeDualGrade

@[expose] public section

/-!
# Reassemble a graded action and raise primary exponents through one shear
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

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {p : ℕ} [Fact p.Prime] [CharP F p] [Finite V]
    {U : Submodule F V} (h : StableSpace σ U)

def reassemble (a : Graded (part σ h) p) (b : Graded (above σ h) p) : Graded σ p where
  W := a.W × b.W
  τ := direct a.τ b.τ
  decomposed := escape_direct _ _ a.decomposed b.decomposed
  dimension := by
    let _ : Module.Finite F V := Module.Finite.of_finite
    let _ : Module.Finite F a.W := Module.Finite.of_finite
    let _ : Module.Finite F b.W := Module.Finite.of_finite
    rw [Module.finrank_prod,a.dimension,b.dimension,add_comm,U.finrank_quotient_add_finrank]
  factors := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := trivial_parts σ h x hx
    exact (direct_ker _ _ x).mpr ⟨a.factors h₀,b.factors h₁⟩
  primary := by
    intro x hx
    obtain ⟨h₀,h₁⟩ := (direct_ker _ _ x).mp hx
    obtain ⟨i,hi⟩ := a.primary x h₀
    obtain ⟨j,hj⟩ := b.primary x h₁
    refine ⟨i+j+1,?_⟩
    rw [pow_succ,pow_mul]
    apply shear_step σ h
    · rw [pow_add,pow_mul,map_pow,hi,one_pow]
    rw [add_comm i,pow_add,pow_mul,map_pow,hj,one_pow]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

