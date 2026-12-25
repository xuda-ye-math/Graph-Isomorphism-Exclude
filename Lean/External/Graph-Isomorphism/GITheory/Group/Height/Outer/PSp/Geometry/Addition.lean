module

public import GITheory.Group.Height.Outer.PSp.Geometry.Multiplication

@[expose] public section

/-!
# One three-coordinate equation forces additivity

Transport the equation x_i + x_j = x_k. Its two binary solutions with
entries zero and one fix the coefficients of the image equation up to
one nonzero factor. Every other solution then gives additivity.
-/

namespace GI.Height.OuterBudget.Symp.Ratios

variable {F ι : Type*} [Field F] {f : (ι → F) → (ι → F)} {σ : F → F}
    (h : Ratios f σ)

include h

theorem transported (φ : (ι → F) →ₗ[F] F) :
    ∃ ψ : (ι → F) →ₗ[F] F, ∀ x : ι → F, ψ (σ ∘ x) = 0 ↔ φ x = 0 := by
  obtain ⟨ψ,hψ⟩ := h.chart.planes φ
  refine ⟨ψ,fun x => ?_⟩
  obtain ⟨a,ha,he⟩ := h.scalar x
  rw [← hψ,he,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right ha]

theorem add (a b : F) : σ (a+b) = σ a + σ b := by
  classical
  obtain ⟨i,j,k,hij,hik,hjk⟩ := h.triple
  let φ : (ι → F) →ₗ[F] F := (LinearMap.proj i : (ι → F) →ₗ[F] F) + LinearMap.proj j - LinearMap.proj k
  obtain ⟨ψ,hψ⟩ := h.transported φ
  have hz := (h.zero_iff 0).mpr rfl
  let v (x y z : F) : ι → F := fun t => if t = i then x else if t = j then y else if t = k then z else 0
  have he (x y z : F) :
      σ x * ψ (Pi.single i 1) + σ y * ψ (Pi.single j 1) + σ z * ψ (Pi.single k 1) = 0 ↔
      x+y = z := by
    have hv : σ ∘ v x y z = σ x • Pi.single i 1 + σ y • Pi.single j 1 + σ z • Pi.single k 1 := by
      funext t
      by_cases hi : t = i
      · subst t
        simp [v,hij,hik]
      by_cases hj : t = j
      · subst t
        simp [v,hi,hjk]
      by_cases hk : t = k
      · subst t
        simp [v,hi,hj]
      simp [v,hi,hj,hk,hz]
    have hw := hψ (v x y z)
    rw [hv,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hw
    simpa only [φ,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.proj_apply,sub_eq_zero,
      v,ite_true,ite_false,Ne.symm hij,Ne.symm hik,Ne.symm hjk] using hw
  have hk := he 0 0 1
  have hi := (he 1 0 1).mpr (add_zero _)
  have hj := (he 0 1 1).mpr (zero_add _)
  simp only [hz,h.one,zero_mul,one_mul,zero_add,add_zero,zero_ne_one,iff_false] at hk hi hj
  have hab := (he a b (a+b)).mpr rfl
  rw [eq_neg_of_add_eq_zero_left hi,eq_neg_of_add_eq_zero_left hj,mul_neg,mul_neg,
    ← neg_add,neg_add_eq_zero,← add_mul] at hab
  exact mul_right_cancel₀ hk hab.symm

theorem injective : Function.Injective σ := by
  intro a b he
  have hx : σ (a + -b) = 0 := by
    rw [h.add,he,← h.add,add_neg_cancel]
    exact (h.zero_iff _).mpr rfl
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (h.zero_iff _).mp hx)

noncomputable def aut [Finite F] : RingAut F := RingEquiv.ofBijective
  ({toFun := σ, map_one' := h.one, map_zero' := (h.zero_iff _).mpr rfl,
    map_add' := h.add, map_mul' := h.mul} : F →+* F)
  (Finite.injective_iff_bijective.mp h.injective)

end GI.Height.OuterBudget.Symp.Ratios
