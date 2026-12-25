module

public import GIReduce.LogSquared.Positions.TreeDualImageCombined

@[expose] public section

/-!
# Transfer scalar-power equations through intertwining linear maps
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
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural Module Polynomial
variable {F V G H : Type} [Field F] [AddCommGroup V] [Module F V] [Group G] [Group H]
    (A : ProjectiveRight F G V) (f : G →* H) {n : ℕ}

variable {W : Type} [AddCommGroup W] [Module F W]
    {u : End F V} {v : End F W} (j : V →ₗ[F] W)

theorem intertwine_power (he : ∀ x, j (u x) = v (j x)) (z : F) (x : V) (m : ℕ) :
    j (((z • u)^m) x) = ((z • v)^m) (j x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ' (z • v),mul_apply_eq_comp,mul_apply_eq_comp,
      LinearMap.smul_apply,LinearMap.smul_apply,map_smul,he,ih]

theorem split_injection (hi : Injective j) (he : ∀ x, j (u x) = v (j x))
    (hs : splitRelation n v) : splitRelation n u := by
  obtain ⟨z,c,hz,hc⟩ := hs
  refine ⟨z,c,LinearMap.ext fun x => hi ?_,hc⟩
  rw [intertwine_power j he,hz,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self,map_smul]

theorem split_surjection (ho : Surjective j) (he : ∀ x, j (u x) = v (j x))
    (hs : splitRelation n u) : splitRelation n v := by
  obtain ⟨z,c,hz,hc⟩ := hs
  refine ⟨z,c,LinearMap.ext fun y => ?_,hc⟩
  obtain ⟨x,rfl⟩ := ho y
  rw [← intertwine_power j he,hz,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self,map_smul]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

