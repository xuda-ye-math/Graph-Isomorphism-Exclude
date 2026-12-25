module

public import GITheory.LogSquared.Classical.MatrixSpan

@[expose] public section

/-!
# A separating family from one subgroup map

Use the entire label set. Entries outside the orbit of the marked label
are zero. On the orbit, the stabilizer condition makes every choice of
representative give the same map.
-/

namespace GI.LogSquared.Classical.Twist.Data

variable {G I K V W : Type*} [Group G] [MulAction G I] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))
    (i : I) (φ : V →ₗ[K] W)

noncomputable def induce (j : I) : V →ₗ[K] W := by
  classical
  exact if h : ∃ g : G, g • i = j then
    (ρ h.choose).arrowCongr (σ h.choose) φ else 0

variable (he : ∀ g : G, g • i = i → ∀ x, φ (ρ g x) = σ g (φ x))

include he

theorem induce_apply (g : G) (x : V) :
    induce ρ σ i φ (g • i) (ρ g x) = σ g (φ x) := by
  have h : ∃ a : G, a • i = g • i := ⟨g,rfl⟩
  have ht : (h.choose⁻¹ * g) • i = i := by
    rw [mul_smul]
    exact (congrArg (fun j => h.choose⁻¹ • j) h.choose_spec.symm).trans (inv_smul_smul _ _)
  have hw := he _ ht x
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,map_inv,map_inv] at hw
  rw [induce,dite_eq_left h,LinearEquiv.arrowCongr_apply]
  change σ h.choose (φ ((ρ h.choose)⁻¹ (ρ g x))) = _
  rw [hw]
  exact (σ h.choose).apply_symm_apply _

theorem induce_equivariant (g : G) (j : I) (x : V) :
    induce ρ σ i φ (g • j) (ρ g x) = σ g (induce ρ σ i φ j x) := by
  by_cases h : ∃ a : G, a • i = j
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨v,rfl⟩ := (ρ a).surjective x
    rw [← mul_smul,← mul_apply_eq_comp,← map_mul,induce_apply ρ σ i φ he,
      induce_apply ρ σ i φ he,map_mul,mul_apply_eq_comp]
  have hn : ¬ ∃ a : G, a • i = g • j := by
    rintro ⟨a,ha⟩
    exact h ⟨g⁻¹*a,by rw [mul_smul,ha,inv_smul_smul]⟩
  rw [induce,dite_eq_right hn,induce,dite_eq_right h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem induced_embedding (hs : Simple (fun g => ρ g)) (hn : φ ≠ 0) :
    Function.Injective (LinearMap.pi (induce ρ σ i φ)) := by
  apply LinearMap.ker_eq_bot.mp
  by_contra h
  have ht : LinearMap.ker (LinearMap.pi (induce ρ σ i φ)) = ⊤ := by
    apply hs _ h
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext j
    obtain ⟨a,rfl⟩ := (MulAction.bijective g).surjective j
    change induce ρ σ i φ (g • a) (ρ g x) = 0
    have hz : induce ρ σ i φ a x = 0 := congrFun hx a
    rw [induce_equivariant ρ σ i φ he,hz,map_zero]
  apply hn
  apply LinearMap.ext
  intro x
  have hz := DFunLike.congr_fun (LinearMap.ker_eq_top.mp ht) (ρ 1 x)
  have h0 : induce ρ σ i φ ((1:G) • i) (ρ 1 x) = 0 := congrFun hz _
  rw [induce_apply ρ σ i φ he,map_one,one_apply_eq_self] at h0
  exact h0

end GI.LogSquared.Classical.Twist.Data
