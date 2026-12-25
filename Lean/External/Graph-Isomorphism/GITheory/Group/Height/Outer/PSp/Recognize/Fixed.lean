module

public import GITheory.Group.Height.Outer.PSp.Recognize.Small
public import GITheory.Group.Height.Outer.PSp.Recognize.Unipotent

@[expose] public section

/-!
# Conjugates with a fixed radical

A one-parameter subgroup preserving the radical must centralize the
element at some nonzero parameter. Applying this to transvections
shows that the orthogonal complement of the radical is fixed
pointwise. Thus the displacement has square zero.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


variable {g : Sp ℓ} [Finite (Sp ℓ)]

theorem commuting_member (h : count g (radical g) < Nat.card F)
    (u : F → Sp ℓ) (add : ∀ c d, u (c+d) = u c * u d)
    (stable : ∀ c x, x ∈ radical g → (u c).val x ∈ radical g) :
    ∃ c, c ≠ 0 ∧ u c * g = g * u c := by
  have one : u 0 = 1 := mul_left_cancel (a := u 0) (by rw [← add,add_zero,mul_one])
  let f (c : F) : candidates g (radical g) := by
    let b := u c * g * (u c)⁻¹
    have hb : u c * g = b * u c := mul_inv_eq_iff_eq_mul.mp rfl
    refine ⟨b,isConj_iff.mpr ⟨u c,rfl⟩,fun x hx => ?_⟩
    have he := transport (u c) hb (stable (-c) x hx)
    rwa [← Symplectic.mul_apply,← add,add_neg_cancel,one] at he
  have hn : ¬ Function.Injective f :=
    fun hi => h.not_ge (Nat.card_le_card_of_injective f hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨c,d,he,hd⟩ := hn
  have hc : u c * g * (u c)⁻¹ = u d * g * (u d)⁻¹ :=
    congrArg (fun a : candidates g (radical g) => a.val) he
  refine ⟨c-d,sub_ne_zero.mpr hd,?_⟩
  have hh := mul_inv_eq_iff_eq_mul.mp hc
  rw [show u c = u d * u (c-d) by rw [← add,add_sub_cancel],mul_assoc,
    ← mul_assoc _ (u d),inv_mul_cancel_right,mul_assoc] at hh
  exact mul_left_cancel hh

omit [Finite (Sp ℓ)] in
theorem scaled_commutes (hℓ : ℓ 1 = 1) (hn : IsNilpotent (delta g))
    {v : E × E} {c : F} (hc : c ≠ 0) (he : scaled ℓ v c * g = g * scaled ℓ v c) :
    g.val v = v := by
  by_cases hv : v = 0
  · rw [hv,map_zero]
  obtain ⟨x,hx⟩ := pair_nonzero hℓ hv
  have ht := congrArg (fun a : Sp ℓ => a.val x) he
  rw [Symplectic.mul_apply,Symplectic.mul_apply,scaled_apply,scaled_apply,hx,mul_one,map_add,map_smul] at ht
  have hs := congrArg (fun y : E × E => c⁻¹ • y) (add_left_cancel ht)
  simp only [smul_smul,inv_mul_cancel₀ hc,one_smul] at hs
  exact fixed_of_smul hn hs.symm

theorem fixed_perp (hℓ : ℓ 1 = 1) (hn : IsNilpotent (delta g))
    (h : count g (radical g) < Nat.card F) : perp ℓ (radical g) ≤ LinearMap.ker (delta g) := by
  intro v hv
  obtain ⟨c,hc,he⟩ := commuting_member h (scaled ℓ v) (scaled_add ℓ v) (by
    intro d x hx
    rwa [scaled_apply,mem_perp_left hv hx,mul_zero,zero_smul,add_zero])
  exact sub_eq_zero.mpr (scaled_commutes hℓ hn hc he)

omit [Finite (Sp ℓ)] in
theorem range_le [Module.Finite F E] (hℓ : ℓ 1 = 1)
    (hf : perp ℓ (radical g) ≤ LinearMap.ker (delta g)) :
    LinearMap.range (delta g) ≤ radical g := by
  intro v hv
  rw [← perp_perp hℓ (radical g)]
  exact mem_perp.mpr fun w hw => mem_perp.mp (range_perp hv) w (hf hw)

end GI.Height.OuterBudget.Symp.Recognize
