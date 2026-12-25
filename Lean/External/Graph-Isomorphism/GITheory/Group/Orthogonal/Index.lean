module

public import GITheory.Group.Orthogonal.Torus

@[expose] public section

/-!
# A rank-one field bound in the orthogonal group

A square scalar acting nontrivially ensures that none of the
nonzero additive root elements enter the center, so the permutation
degree estimate applies after taking a central quotient.
-/

namespace GI.Orthogonal

variable {F Z T : Type*} [Field F] [Finite F] [AddCommGroup Z] [Module F Z] [Group T]
  {R : QuadraticForm F Z} {v : Z}
  {K : Subgroup (Model F Z ≃ₗ[F] Model F Z)}

private theorem nonsquare_action (hf : 4 ≤ Nat.card F) : ∃ c : Fˣ, (c : F)^2 ≠ 1 := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨c,fun h => ?_⟩
  have ht := orderOf_le_of_pow_eq_one (by decide : 0 < 2)
    (show c^2 = 1 by apply Units.ext; simpa using h)
  rw [hc,Nat.card_units] at ht
  omega

theorem power (hf : 4 ≤ Nat.card F) (hv : v ≠ 0)
    (hl : ⁅group (form R),group (form R)⁆ ≤ K)
    (q : K →* T) (hk : q.ker ≤ Subgroup.center K) : PowerScalars T F 2 := by
  obtain ⟨c,hc⟩ := nonsquare_action hf
  have hc' : c.val ≠ 1 := fun he => hc (by rw [he,one_pow])
  let u (a : F) : K := ⟨shear R v a,hl (shear_derived R v c hc' a)⟩
  let t (b : Fˣ) : K := ⟨scale Z (b^2),hl (scale_sq R b)⟩
  have hw (b : Fˣ) (a : F) : t b * u a = u ((b : F)^2 * a) * t b := by
    apply Subtype.ext
    exact scale_shear R v (b^2) a
  have hi : Function.Injective u := fun _ _ he => shear_injective R v hv (congrArg Subtype.val he)
  have hu (a : F) (ha : q (u a) = 1) : a = 0 := by
    have he := Subgroup.mem_center_iff.mp (hk (show u a ∈ q.ker from ha)) (t c)
    rw [hw] at he
    have ht := hi (mul_right_cancel he)
    by_contra hn
    exact hc (mul_right_cancel₀ hn (ht.trans (one_mul a).symm))
  refine ⟨fun a => q (u a),?_,fun a b => ?_,fun b => ⟨q (t b),fun a => ?_⟩⟩
  · intro a b hab
    apply sub_eq_zero.mp
    apply hu
    have he : u (a-b) = u a * (u b)⁻¹ := Subtype.ext (shear_mul_inv R v a b).symm
    rw [he,map_mul,map_inv,show q (u a) = q (u b) from hab,mul_inv_cancel]
  · change q (u (a+b)) = q (u a) * q (u b)
    rw [← map_mul,show u (a+b) = u a * u b from Subtype.ext (shear_add R v a b)]
  · rw [← map_mul,← map_mul,hw]

theorem degree [Finite T] [Nontrivial T] {d : ℕ} (hv : v ≠ 0)
    (hl : ⁅group (form R),group (form R)⁆ ≤ K)
    (q : K →* T) (hk : q.ker ≤ Subgroup.center K) (hd : EmbedsSym d T) :
    Nat.card F ≤ 2*d := by
  by_cases hf : 4 ≤ Nat.card F
  · exact hd.field_size (power hf hv hl q hk) (by decide)
  · have := hd.two_le
    omega

end GI.Orthogonal
