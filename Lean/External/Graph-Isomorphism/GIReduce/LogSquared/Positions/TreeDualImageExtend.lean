module

public import GIReduce.LogSquared.Positions.TreeDualImageScalar

@[expose] public section

/-!
# Scalar extension of the projective action and its exact commuting operators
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
variable (E : Type) [Field E] [Algebra F E]

def extendAction : ProjectiveRight E G (TensorProduct F E V) where
  act g := LinearEquiv.baseChange F E V V (A.act g)
  act_mul g h := by
    obtain ⟨c,hc⟩ := A.act_mul g h
    refine ⟨Units.map (algebraMap F E).toMonoidHom c,fun x => ?_⟩
    have he : (A.act (g*h)).toLinearMap =
        (c : F) • ((A.act h).toLinearMap * (A.act g).toLinearMap) := LinearMap.ext hc
    change LinearMap.baseChange E (A.act (g*h)).toLinearMap x =
      algebraMap F E (c : F) • (LinearMap.baseChange E (A.act h).toLinearMap
        (LinearMap.baseChange E (A.act g).toLinearMap x))
    rw [he,LinearMap.baseChange_smul,LinearMap.baseChange_mul,
      LinearMap.smul_apply,mul_apply_eq_comp,IsScalarTower.algebraMap_smul]

theorem extend_exact {x y : G} (h : Discrepancy.Exact A x y) :
    Discrepancy.Exact (extendAction A E) x y := by
  have he : (A.act x).toLinearMap * (A.act y).toLinearMap =
      (A.act y).toLinearMap * (A.act x).toLinearMap := LinearMap.ext h
  have hd := congrArg (LinearMap.baseChange E) he
  rw [LinearMap.baseChange_mul,LinearMap.baseChange_mul] at hd
  exact fun v => LinearMap.congr_fun hd v

theorem extend_power {g : G} {c : F} (h : (A.act g).toLinearMap ^ n = c • (1 : End F V)) :
    ((extendAction A E).act g).toLinearMap ^ n =
      algebraMap F E c • (1 : End E (TensorProduct F E V)) := by
  change (LinearMap.baseChange E (A.act g).toLinearMap)^n = _
  rw [← LinearMap.baseChange_pow,h,LinearMap.baseChange_smul,LinearMap.baseChange_one,
    IsScalarTower.algebraMap_smul]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

