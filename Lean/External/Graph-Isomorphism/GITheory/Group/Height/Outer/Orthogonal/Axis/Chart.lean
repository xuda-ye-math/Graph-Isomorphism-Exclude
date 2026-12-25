module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Membership
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Model

@[expose] public section

/-!
# Moving a singular line into the affine chart

The translates of the opposite axis detect every nonzero vector by
polar pairing. This follows by taking a second difference of the
quadratic term. Conjugating the shears by the axis exchange therefore
moves any nonzero vector to one with nonzero second coordinate.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

theorem as_point (e : Model F Z) (hq : form R e = 0) (hb : e.1.2 ≠ 0) :
    e = e.1.2 • point R (e.1.2⁻¹ • e.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (smul_inv_smul₀ hb _).symm
  · change e.1.1 = e.1.2 * -R (e.1.2⁻¹ • e.2)
    rw [QuadraticMap.map_smul,smul_eq_mul]
    unfold form at hq
    field_simp
    exact eq_neg_of_add_eq_zero_left hq
  · exact (mul_one _).symm

theorem exchange_normalizes (R : QuadraticForm F Z) :
    exchange F Z ∈ Subgroup.normalizer (Omega R) :=
  Subgroup.normalizer_commutator_ge_left _ _ (exchange_mem R)

variable [Finite Z] (hr : Regular R)

include hr in
theorem chart_witness (e : Model F Z) (he : e ≠ 0) :
    ∃ x : Z, e.1.2 - polar R e.2 x - e.1.1 * R x ≠ 0 := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  by_contra! h
  have hb : e.1.2 = 0 := by simpa using h 0
  obtain ⟨u,v,hp⟩ := Levi.nonzero_pair R hr.nondeg
  have huv := h (u+v)
  rw [polar_add_right,QuadraticMap.map_add R] at huv
  have ha : e.1.1 = 0 := by
    apply mul_right_cancel₀ hp
    rw [zero_mul]
    linear_combination h u + h v - huv - hb
  have hz : e.2 = 0 := hr.nondeg.1 _ fun x => by simpa [ha,hb] using h x
  exact he (Prod.ext (Prod.ext ha hb) hz)

variable [Finite F]

include hr in
theorem move_to_chart (e : Model F Z) (he : e ≠ 0) :
    ∃ g : Omega R, (g.val e).1.2 ≠ 0 := by
  obtain ⟨x,hx⟩ := chart_witness hr e he
  have hg := (Subgroup.mem_normalizer_iff.mp (exchange_normalizes R) _).mp (shift_mem hr x)
  refine ⟨⟨_,hg⟩,?_⟩
  change (exchange F Z (shear R x 1 (exchange F Z e))).1.2 ≠ 0
  simpa only [exchange_apply,shear_apply,move,mul_one,one_mul,one_pow] using hx

end GI.Height.OuterBudget.Quad
