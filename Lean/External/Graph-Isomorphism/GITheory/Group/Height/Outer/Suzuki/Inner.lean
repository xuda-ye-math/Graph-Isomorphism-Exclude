module

public import GITheory.Group.Height.Outer.Suzuki.Weights

@[expose] public section

/-!
# Torus-fixing automorphisms for a nontrivial twist

Applying multiplicativity to the product of two translations rules
out the extra second-coordinate term. The remaining scalar is
implemented by a diagonal conjugation.
-/

namespace GI.Suzuki

open GI.Height.OuterBudget.Opposite
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

theorem Weights.nonzero {a : MulAut (group π)} {l d : F} (ha : Weights a l d) : l ≠ 0 := by
  intro h
  have he : a (shift π 0 1) = a (shift π 0 0) := by
    rw [ha,ha,h]
    simp
  exact one_ne_zero ((shift_eq_iff π).mp (a.injective he)).2

include hπ in
theorem Weights.vanish {a : MulAut (group π)} {l d x : F} (ha : Weights a l d)
    (hx : π x ≠ x) : d = 0 := by
  have hn : π x + x ≠ 0 := fun he => hx (add_right_cancel (he.trans (twice hπ x).symm))
  have hm := congrArg a (shift_mul hπ x 0 1 0)
  rw [map_mul,ha,ha,ha,shift_mul hπ] at hm
  have he := ((shift_eq_iff π).mp hm).2
  simp only [mul_one,map_one,zero_add,zero_mul,add_zero,map_add,map_mul,one_mul] at he
  apply (mul_eq_zero.mp (show (π x + x) * d = 0 from ?_)).resolve_left hn
  linear_combination -he

theorem Weights.inner [IsSimpleGroup (group π)] {a : A hπ} {l d x : F}
    (ha : Weights a.val l d) (hx : π x ≠ x) : a.val ∈ GI.Simple.inner (group π) := by
  obtain rfl := ha.vanish hπ hx
  obtain ⟨c,hc⟩ := torus_parameter (π := π) ha.nonzero
  have ht : diagonal π c ∈ common (U hπ) (V hπ) := by
    rw [common_eq]
    exact ⟨c,rfl⟩
  let b : A hπ := ⟨MulAut.conj (diagonal π c),(mem_pair _ _ _).mpr
    ⟨Subgroup.mem_normalizer_iff_map_conj_eq.mp ht.1,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp ht.2⟩⟩
  have hb : b * a = 1 := by
    apply pair_ext hπ
    rintro _ ⟨u,v,rfl⟩
    change diagonal π c * a.val (shift π u v) * (diagonal π c)⁻¹ = shift π u v
    rw [mul_inv_eq_iff_eq_mul,ha,shift_diagonal hπ,hc,mul_zero,zero_add,mul_comm u,mul_comm v]
  refine ⟨(diagonal π c)⁻¹,?_⟩
  rw [map_inv]
  exact congrArg Subtype.val (inv_eq_of_mul_eq_one_right hb)

end GI.Suzuki
