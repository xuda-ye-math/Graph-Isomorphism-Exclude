module

public import GITheory.Group.Height.Outer.PSp.Lines.Center

@[expose] public section

/-!
# Projective transvections retain their directions

Two transvections equal in a central quotient are already equal in the
cover. Orthogonality of the directions is equivalent to commutation
of any two nonidentity transvections in the quotient.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

@[simp] theorem scaled_zero_vector (ℓ : E →ₗ[F] F) (c : F) : scaled ℓ 0 c = 1 := by
  apply Symplectic.ext
  intro z
  rw [scaled_apply,smul_zero,add_zero]
  rfl

theorem scaled_ne_one (hℓ : ℓ 1 = 1) {v : E × E} {c : F} (hv : v ≠ 0) (hc : c ≠ 0) :
    scaled ℓ v c ≠ 1 := by
  obtain ⟨u,hu⟩ := pair_nonzero hℓ hv
  intro h
  have he := congrArg (fun a : Sp ℓ => a.val u) h
  change u + (c * pair ℓ v u) • v = u at he
  rw [hu,mul_one,add_eq_left] at he
  exact smul_ne_zero hc hv he

variable (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hk : q.ker ≤ Subgroup.center (Sp ℓ))

include hℓ hk

theorem scaled_equal {v w : E × E} {c d : F} (hv : v ≠ 0)
    (he : q (scaled ℓ v c) = q (scaled ℓ w d)) : scaled ℓ v c = scaled ℓ w d := by
  have hk' : scaled ℓ v c * (scaled ℓ w d)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨a,_,ha⟩ := scalar_center hℓ _ (hk hk')
  have h (z : E × E) : (scaled ℓ v c).val z = a • (scaled ℓ w d).val z := by
    rw [← ha,← Symplectic.mul_apply,inv_mul_cancel_right]
  have hz := h v
  rw [scaled_apply,pair_self,mul_zero,zero_smul,add_zero,scaled_apply] at hz
  have hu : a = 1 := by
    by_cases h0 : pair ℓ w v = 0
    · rw [h0,mul_zero,zero_smul,add_zero] at hz
      exact (smul_left_injective F hv) (hz.symm.trans (one_smul F v).symm)
    have hm := congrArg (pair ℓ w) hz
    rw [pair_smul,pair_add,pair_smul,pair_self,mul_zero,add_zero] at hm
    exact mul_right_cancel₀ h0 (hm.symm.trans (one_mul _).symm)
  apply Symplectic.ext
  exact fun z => by rw [h,hu,one_smul]

theorem project_ne_one {v : E × E} {c : F} (hv : v ≠ 0) (hc : c ≠ 0) :
    q (scaled ℓ v c) ≠ 1 := by
  intro he
  have hx : q (scaled ℓ v c) = q (scaled ℓ v 0) := by rw [scaled_zero,map_one,he]
  exact scaled_ne_one hℓ hv hc ((scaled_equal hℓ q hk hv hx).trans (scaled_zero _ _))

theorem commute_iff {v w : E × E} {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    Commute (q (scaled ℓ v c)) (q (scaled ℓ w d)) ↔ pair ℓ v w = 0 := by
  have ht := congrArg q (scaled_conjugate (scaled ℓ v c) w d)
  rw [map_mul,map_mul,map_inv,scaled_apply] at ht
  constructor
  · intro h
    by_contra h0
    have hw : w ≠ 0 := by
      rintro rfl
      exact h0 (map_zero (form ℓ v))
    rw [h.eq,mul_inv_cancel_right] at ht
    have he := scaled_equal hℓ q hk hw ht
    have hm := congrArg (fun a : Sp ℓ => a.val w) he
    rw [scaled_apply,scaled_apply,pair_self,mul_zero,zero_smul,add_zero,
      add_pair,pair_self,zero_add,smul_pair] at hm
    have hn : w + (c * pair ℓ v w) • v ≠ 0 := by
      rw [← scaled_apply]
      exact (map_ne_zero_iff _ (scaled ℓ v c).val.injective).mpr hw
    exact smul_ne_zero (mul_ne_zero hd (mul_ne_zero (mul_ne_zero hc h0) h0)) hn
      (add_eq_left.mp hm.symm)
  intro h
  rw [h,mul_zero,zero_smul,add_zero,mul_inv_eq_iff_eq_mul] at ht
  exact ht

end GI.Height.OuterBudget.Symp
