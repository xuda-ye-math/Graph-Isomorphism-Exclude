module

public import GITheory.Group.Height.Outer.PSp.Lines.Projective

@[expose] public section

/-!
# A single centralizer determines the root line

Centralizing one transvection forces centralization of every transvection
on its line. Testing this inclusion on all transvections recovers the
line by nondegeneracy. Finiteness of the fields is unnecessary here.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

theorem line_of_orthogonal (hℓ : ℓ 1 = 1) {v w : E × E} (hv : v ≠ 0)
    (h : ∀ x, pair ℓ v x = 0 → pair ℓ w x = 0) : ∃ a : F, w = a • v := by
  obtain ⟨z,hz⟩ := pair_nonzero hℓ hv
  refine ⟨pair ℓ w z,?_⟩
  apply sub_eq_zero.mp
  apply (form_nondeg hℓ).1
  intro x
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have h0 : pair ℓ v (x + (-pair ℓ v x) • z) = 0 := by
    rw [pair_add,pair_smul,hz,mul_one,add_neg_cancel]
  have ht := h _ h0
  rw [pair_add,pair_smul,neg_mul,← sub_eq_add_neg,sub_eq_zero] at ht
  rw [form_apply,form_apply,smul_pair,ht,mul_comm]

theorem centralizer_transfer (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) {v : E × E} (hv : v ≠ 0)
    {x : T} (h : Commute x (q (scaled ℓ v 1))) (c : F) : Commute x (q (scaled ℓ v c)) := by
  obtain ⟨g,rfl⟩ := hq x
  have he := congrArg q (scaled_conjugate g v 1)
  rw [map_mul,map_mul,map_inv,h.eq,mul_inv_cancel_right] at he
  have hs := scaled_equal hℓ q hk hv he
  have ht : scaled ℓ v c = scaled ℓ (g.val v) c := by
    apply Symplectic.ext
    intro z
    have hz := congrArg (fun a : Sp ℓ => a.val z) hs
    rw [scaled_apply,scaled_apply,one_mul,one_mul] at hz
    rw [scaled_apply,scaled_apply,mul_smul,mul_smul,add_left_cancel hz]
  have hq' := congrArg q (scaled_conjugate g v c)
  rw [map_mul,map_mul,map_inv,← ht,mul_inv_eq_iff_eq_mul] at hq'
  exact hq'

theorem commute_map_iff (e : MulAut T) (a b : T) :
    Commute (e a) (e b) ↔ Commute a b := by
  change e a * e b = e b * e a ↔ a * b = b * a
  rw [← map_mul,← map_mul,e.injective.eq_iff]

theorem image_line (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) (e : MulAut T)
    {v w u : E × E} {a c d : F} (hv : v ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0)
    (h : e (q (scaled ℓ v 1)) = q (scaled ℓ w a))
    (h' : e (q (scaled ℓ v c)) = q (scaled ℓ u d)) :
    ∃ b : F, e (q (scaled ℓ v c)) = q (scaled ℓ w b) := by
  by_cases hd : d = 0
  · exact ⟨0,by rw [h',hd,scaled_zero,scaled_zero]⟩
  have hl : ∀ x, pair ℓ w x = 0 → pair ℓ u x = 0 := by
    intro x hx
    obtain ⟨z,hz⟩ := e.surjective (q (scaled ℓ x 1))
    have hc := (commute_iff hℓ q hk ha one_ne_zero).mpr hx
    rw [← h,← hz,commute_map_iff] at hc
    apply (commute_iff hℓ q hk hd one_ne_zero).mp
    rw [← h',← hz,commute_map_iff]
    exact (centralizer_transfer hℓ q hq hk hv hc.symm c).symm
  obtain ⟨r,rfl⟩ := line_of_orthogonal hℓ hw hl
  exact ⟨d*r^2,by rw [h',scaled_smul]⟩

end GI.Height.OuterBudget.Symp
