module

public import GIReduce.LogSquared.Positions.TreeDualCutoff

@[expose] public section

/-!
# Independent columns bound all maps out of one simple module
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

open Module
variable {R W V : Type} [Ring R] [AddCommGroup W] [Module R W] [IsSimpleModule R W]
    [AddCommGroup V] [Module R V] [IsSemisimpleModule R V]

theorem retract (f : W →ₗ[R] V) (hf : f ≠ 0) : ∃ g : V →ₗ[R] W, ∀ x, g (f x) = x := by
  let e := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
  obtain ⟨X,hX⟩ := exists_isCompl f.range
  refine ⟨e.symm.toLinearMap.comp (f.range.projectionOnto X hX), fun x => ?_⟩
  change e.symm (f.range.projectionOnto X hX (e x : V)) = x
  rw [Submodule.projectionOnto_apply_left hX,e.symm_apply_apply]

theorem column_bound [Finite V] [Finite W] :
    Nat.card (W →ₗ[R] V) ^ finrank (End R W) W ≤ Nat.card V := by
  classical
  let D := End R W
  let _ : Module.Finite D W := Module.Finite.of_finite
  let t := finrank D W
  let b := finBasis D W
  let ev (f : Fin t → W →ₗ[R] V) := ∑ i, f i (b i)
  have hi : Function.Injective ev := by
    intro f g he
    funext i
    by_contra hn
    obtain ⟨p,hp⟩ := retract (f i - g i) (sub_ne_zero.mpr hn)
    let a (j : Fin t) : D := p.comp (f j - g j)
    have hz : ∑ j, a j • b j = 0 := by
      change ∑ j, p (f j (b j) - g j (b j)) = 0
      rw [← map_sum,Finset.sum_sub_distrib,show ∑ j, f j (b j) = _ from he,sub_self,map_zero]
    have ha := Fintype.linearIndependent_iff.mp b.linearIndependent a hz i
    apply hn
    exact sub_eq_zero.mp (LinearMap.ext fun x => by
      have h : x = 0 := (hp x).symm.trans (DFunLike.congr_fun ha x)
      rw [h,map_zero,map_zero])
  have h := Nat.card_le_card_of_injective ev hi
  rw [Nat.card_fun,Nat.card_fin] at h
  exact h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

