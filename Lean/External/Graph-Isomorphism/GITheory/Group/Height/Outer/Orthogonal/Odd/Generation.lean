module

public import GITheory.Group.Height.Outer.PSp.Recognize.Frame

@[expose] public section

/-!
# Generation of the symplectic group by transvections

For an isometry fixing a subspace pointwise, the difference between
any vector and its image is orthogonal to that subspace. One or two
transvections in the perpendicular space correct the image, enlarging
the fixed space strictly. The subspace need not be isotropic.
-/

namespace GI.Height.OuterBudget.Quad.OddSpace

open GI.Symplectic GI.Height.OuterBudget.Symp GI.Height.OuterBudget.Symp.Recognize

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}
  {W : Submodule F (E × E)} {x y : E × E}
  {H : Subgroup (Sp ℓ)} (hh : ∀ v c, scaled ℓ v c ∈ H)

include hh in
theorem step (hd : y - x ∈ perp ℓ W) (hp : pair ℓ y x ≠ 0) :
    ∃ g ∈ H, (∀ v ∈ W, g.val v = v) ∧ g.val x = y := by
  refine ⟨scaled ℓ (y-x) (pair ℓ y x)⁻¹,hh _ _,fun v hv => ?_,?_⟩
  · rw [scaled_apply,mem_perp_left hd hv,mul_zero,zero_smul,add_zero]
  have he : pair ℓ (y-x) x = pair ℓ y x := by
    rw [← form_apply,map_sub,LinearMap.sub_apply,form_apply,form_apply,pair_self,sub_zero]
  rw [scaled_apply,he,inv_mul_cancel₀ hp,one_smul,add_sub_cancel]

variable [Module.Finite F E]

theorem common (hℓ : ℓ 1 = 1) (hx : x ∉ W) (hy : y ∉ W) :
    ∃ z ∈ perp ℓ W, pair ℓ z x ≠ 0 ∧ pair ℓ z y ≠ 0 := by
  obtain ⟨a,ha,ha'⟩ := dual_witness hℓ hx
  obtain ⟨b,hb,hb'⟩ := dual_witness hℓ hy
  by_cases hay : pair ℓ a y = 0
  · by_cases hbx : pair ℓ b x = 0
    · exact ⟨a+b,(perp ℓ W).add_mem ha hb,by rwa [add_pair,hbx,add_zero],
        by rwa [add_pair,hay,zero_add]⟩
    exact ⟨b,hb,hbx,hb'⟩
  exact ⟨a,ha,ha',hay⟩

include hh in
theorem correct (hℓ : ℓ 1 = 1) (hx : x ∉ W) (hy : y ∉ W) (hd : y - x ∈ perp ℓ W) :
    ∃ g ∈ H, (∀ v ∈ W, g.val v = v) ∧ g.val x = y := by
  by_cases hp : pair ℓ y x = 0
  · obtain ⟨z,hz,hx',hy'⟩ := common hℓ hx hy
    have h₁ : x + z - x ∈ perp ℓ W := by rwa [add_sub_cancel_left]
    have h₂ : y - (x + z) ∈ perp ℓ W := by
      rw [← sub_sub]
      exact (perp ℓ W).sub_mem hd hz
    obtain ⟨g,hg,hg',hgx⟩ := step hh h₁ (by rwa [add_pair,pair_self,zero_add])
    obtain ⟨f,hf,hf',hfy⟩ := step hh h₂ (by
      rw [pair_add,hp,zero_add,pair_skew]
      exact neg_ne_zero.mpr hy')
    exact ⟨f*g,H.mul_mem hf hg,fun v hv => by rw [Symplectic.mul_apply,hg' v hv,hf' v hv],
      by rw [Symplectic.mul_apply,hgx,hfy]⟩
  exact step hh hd hp

include hh in
theorem generated (hℓ : ℓ 1 = 1) : H = ⊤ := by
  suffices hf : ∀ (W : Submodule F (E × E)) (f : Sp ℓ), (∀ v ∈ W, f.val v = v) → f ∈ H by
    exact (H.eq_top_iff').mpr fun f => hf ⊥ f (by simp)
  intro W
  induction W using WellFoundedGT.induction with
  | ind W ih =>
    intro f hf
    by_cases ht : W = ⊤
    · have he : f = 1 := Symplectic.ext fun x => hf x (by rw [ht]; trivial)
      rw [he]
      exact H.one_mem
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    have hy : f.val x ∉ W := fun h => hx (f.val.injective (hf _ h) ▸ h)
    have hd : x - f.val x ∈ perp ℓ W := by
      apply mem_perp.mpr
      intro v hv
      rw [← form_apply,map_sub,form_apply,form_apply,sub_eq_zero]
      exact (by simpa only [hf v hv] using (preserve f v x).symm)
    obtain ⟨g,hg,hg',he⟩ := correct hh hℓ hy hx hd
    let U := (g*f).val.toLinearMap.eqLocus LinearMap.id
    have hu : W ≤ U := by
      intro v hv
      change (g*f).val v = v
      rw [Symplectic.mul_apply,hf v hv,hg' v hv]
    have hlt : W < U := lt_of_le_of_ne hu (fun h => hx (h.symm ▸ (show x ∈ U from he)))
    exact (H.mul_mem_cancel_left hg).mp (ih U hlt (g*f) (fun _ hv => hv))

end GI.Height.OuterBudget.Quad.OddSpace
