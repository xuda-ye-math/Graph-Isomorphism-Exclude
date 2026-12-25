module

public import GITheory.LogSquared.Classical.Chart

@[expose] public section

/-!
# A division-free projector onto a rational cell

Sum over all directions, subtracting their coordinate along e before
each action. This repeats each kernel element p times, so no kernel
basis or enumeration of the representation space is required.
-/

namespace GI.LogSquared.Classical
open Module Multiplicative

variable {p : ℕ} [Fact p.Prime] {U K V : Type*} [AddCommGroup U]
    [Module (ZMod p) U] [Fintype U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V)) (f : Dual (ZMod p) U) (e : U)

def gather : V →ₗ[K] V :=
  ∑ u : U, (ρ (ofAdd (u - f u • e))).toLinearMap

theorem gather_apply (x : V) :
    gather ρ f e x = ∑ u : U, act ρ (u - f u • e) x := by
  simp [gather,LinearMap.sum_apply,act]

theorem gather_fixed (x : V) (v : U) (h : f v = 0) :
    act ρ v (gather ρ f e x) = gather ρ f e x := by
  rw [gather_apply]
  change ρ _ (∑ _ : U, _) = _
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ ?_
  intro u
  change act ρ v (act ρ (u - f u • e) x) = act ρ (v+u - f (v+u) • e) x
  rw [← add,map_add,h,zero_add,add_sub_assoc]

def project : V →ₗ[K] V :=
  p • gather ρ f e - (line ρ (p := p) e).comp (gather ρ f e)

theorem project_apply (x : V) :
    project ρ f e x = p • gather ρ f e x - avg ρ p e (gather ρ f e x) := by
  simp only [project,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rfl

theorem project_mem (he : f e = 1) (x : V) : project ρ f e x ∈ cell ρ f := by
  rw [project_apply]
  apply mem ρ f he
  · intro u hu
    change ρ _ (_ - _) = _
    rw [map_sub,map_nsmul]
    change p • act ρ u _ - act ρ u _ = _
    rw [commute,gather_fixed ρ f e x u hu]
  · change line ρ (p := p) e (_ - _) = 0
    rw [map_sub,map_nsmul]
    have h (j : ZMod p) : act ρ (j • e) (avg ρ p e (gather ρ f e x)) =
        avg ρ p e (gather ρ f e x) := by
      unfold avg
      change ρ _ (∑ _ : ZMod p, _) = _
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ ?_
      intro i
      change act ρ (j • e) (act ρ (i • e) _) = act ρ ((j+i) • e) _
      rw [add_smul,add]
    change p • avg ρ p e _ - (∑ j : ZMod p, act ρ (j • e) _) = 0
    simp only [h,Finset.sum_const,Finset.card_univ,ZMod.card,sub_self]

theorem project_cell (he : f e = 1) {x : V} (hx : x ∈ cell ρ f) :
    project ρ f e x = p • (Fintype.card U • x) := by
  have h (u : U) := hx.1 (u - f u • e) (by simp [he])
  have hg : gather ρ f e x = Fintype.card U • x := by
    rw [gather_apply]
    simp only [h,Finset.sum_const,Finset.card_univ]
  rw [project_apply,hg]
  change _ - line ρ (p := p) e _ = _
  rw [map_nsmul,hx.2 e he,smul_zero,sub_zero]

end GI.LogSquared.Classical
