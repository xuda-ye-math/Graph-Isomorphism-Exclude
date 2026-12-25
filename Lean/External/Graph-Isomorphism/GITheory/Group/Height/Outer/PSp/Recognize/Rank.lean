module

public import GITheory.Group.Height.Outer.PSp.Recognize.Mixed

@[expose] public section

/-!
# Rank one and the exceptional rank-two form

If the radical is a line then the displacement has the transvection
formula. In rank two a nonzero vector in the radical perpendicular to
any prescribed direction forces the displacement form to alternate.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g : Sp ℓ}

theorem symmetry (hr : LinearMap.range (delta g) ≤ radical g) (x y : E × E) :
    pair ℓ (delta g x) y = pair ℓ (delta g y) x := by
  have hx := hr (LinearMap.mem_range_self (delta g) x)
  have hy := hr (LinearMap.mem_range_self (delta g) y)
  have he := preserve g x y
  rw [apply_delta g x,apply_delta g y,add_pair,pair_add,pair_add,
    mem_perp_left (radical_perp hx) hy,add_zero,pair_skew ℓ x (delta g y),
    add_assoc] at he
  exact (neg_add_eq_zero.mp (add_left_cancel (he.trans (add_zero _).symm))).symm

variable [Module.Finite F E]

theorem rank_one (hℓ : ℓ 1 = 1) (hr : LinearMap.range (delta g) ≤ radical g)
    (hd : finrank F (radical g) = 1) :
    ∃ (v : E × E) (c : F), g = scaled ℓ v c := by
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show radical g ≠ ⊥ by intro h; rw [h,finrank_bot] at hd; contradiction)
  have hs : Submodule.span F {v} = radical g := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [hd,finrank_span_singleton hv']
  have hc (x : E × E) : ∃ c : F, c • v = delta g x := by
    apply Submodule.mem_span_singleton.mp
    rw [hs]
    exact hr (LinearMap.mem_range_self _ _)
  obtain ⟨w,hw⟩ := pair_nonzero hℓ hv'
  obtain ⟨c,hc'⟩ := hc w
  refine ⟨v,c,?_⟩
  apply Symplectic.ext
  intro x
  obtain ⟨d,hd'⟩ := hc x
  have h := symmetry hr x w
  rw [← hd',← hc',smul_pair,smul_pair,hw,mul_one] at h
  rw [apply_delta g x,scaled_apply,← hd',h]

omit [Module.Finite F E] in
theorem perpendicular_vector (hd : 1 < finrank F (radical g)) (v : E × E) :
    ∃ y ∈ radical g, y ≠ 0 ∧ pair ℓ v y = 0 := by
  by_contra! h
  let f := (form ℓ v).comp (radical g).subtype
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro y hy
    have he : pair ℓ v y.val = 0 := hy
    exact (show y = 0 from Subtype.ext (by by_contra hn; exact h _ y.property hn he)) ▸
      (⊥ : Submodule F (radical g)).zero_mem
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at he
  exact hd.not_ge he

omit [Module.Finite F E] in
theorem alternating [Finite (Sp ℓ)] (hc : count g (radical g) < Nat.card F)
    (hd : 1 < finrank F (radical g)) (v : E × E) : pair ℓ v (delta g v) = 0 := by
  obtain ⟨y,hy,hn,h⟩ := perpendicular_vector hd v
  exact quadratic_test hc h hy hn

end GI.Height.OuterBudget.Symp.Recognize
