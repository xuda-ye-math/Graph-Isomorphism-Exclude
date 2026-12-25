module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Pair

@[expose] public section

/-!
# The effective coefficient images preserve every passing label

The two corrections are taken on the charged space. Units of either
image lift back to units of the supplied coefficient algebra.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W} (h : Components.Fixed P R V U L)

private theorem preimage {D T : Type*} [Ring D] [Algebra F D] [Finite D]
    [AddCommGroup T] [Module F T] (π : D →ₐ[F] RowEnd F T) (u : π.rangeˣ) :
    ∃ a : Dˣ, Units.map π.rangeRestrict.toMonoidHom a = u := by
  obtain ⟨a,ha⟩ := units_surjective F (A := D) (B := ↥π.range)
    π.rangeRestrict.toRingHom π.rangeRestrict_surjective u
  exact ⟨a,Units.ext ha⟩

namespace Movement

variable {h} [Finite W] (s : Movement h)

theorem corrected (g : G) (x : V) (a : P.coeffˣ) (b : R.coeffˣ) :
    (s.pair.move g (Units.map (post h).rangeRestrict.toMonoidHom a)
      (Units.map (pre h).rangeRestrict.toMonoidHom (Units.opEquiv.symm (op b))) x).val =
      ((s.r g * (Units.map R.coeff.val.toMonoidHom b)⁻¹)⁻¹).val * x.val *
        (s.p g * Units.map P.coeff.val.toMonoidHom a).val := by
  rw [Pair.move_apply,Context.move_apply,mul_inv_rev,inv_inv,Units.val_mul,Units.val_mul]
  change b.val.val * (((s.r g)⁻¹).val * x.val * (s.p g).val * a.val.val) =
    b.val.val * ((s.r g)⁻¹).val * x.val * ((s.p g).val * a.val.val)
  simp only [mul_assoc]

theorem solutions (x y : V) :
    s.pair.solutions x y = Components.solutions P R x.val y.val := by
  ext g
  constructor
  · rintro ⟨u,v,hv⟩
    let _ : Finite R.coeffᵐᵒᵖ := Finite.of_injective unop unop_injective
    obtain ⟨a,rfl⟩ := preimage (F := F) (D := ↥P.coeff) (T := ↥V) (post h) u
    obtain ⟨c,rfl⟩ := preimage (F := F) (D := R.coeffᵐᵒᵖ) (T := ↥V) (pre h) v
    let b : R.coeffˣ := (Units.opEquiv c).unop
    have hb : Units.opEquiv.symm (op b) = c := Units.opEquiv.symm_apply_apply c
    let p := Units.map P.coeff.val.toMonoidHom a
    let r := Units.map R.coeff.val.toMonoidHom b
    have hp : P.allows 1 p := (P.one_iff _).mpr a.val.property
    have hr : R.allows 1 r⁻¹ := (R.one_iff _).mpr (b⁻¹).val.property
    refine ⟨s.p g * p,s.r g * r⁻¹,(P.right hp).mpr (s.hp g),(R.right hr).mpr (s.hr g),
      (Components.Pass.eq_iff _ _).mpr ?_⟩
    rw [← s.corrected g x a b,hb,hv]
  · rintro ⟨p,r,hr⟩
    let a := restrictUnit P.coeff ((s.p g)⁻¹ * p) (P.quotient (s.hp g) hr.right).2
    let b := restrictUnit R.coeff (r⁻¹ * s.r g) (R.quotient hr.left (s.hr g)).2
    have ha : Units.map P.coeff.val.toMonoidHom a = (s.p g)⁻¹ * p := Units.ext rfl
    have hb : Units.map R.coeff.val.toMonoidHom b = r⁻¹ * s.r g := Units.ext rfl
    refine ⟨Units.map (post h).rangeRestrict.toMonoidHom a,
      Units.map (pre h).rangeRestrict.toMonoidHom (Units.opEquiv.symm (op b)),Subtype.ext ?_⟩
    rw [s.corrected,ha,hb,mul_inv_rev,inv_inv,mul_inv_cancel_left,mul_inv_cancel_right]
    exact (Components.Pass.eq_iff _ _).mp hr.eq

end Movement

end GI.Auxiliary.SingleExponential.Rectangle
