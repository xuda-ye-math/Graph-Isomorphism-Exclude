module

public import GITheory.Position.Algebra.Separation

@[expose] public section

/-!
# Transport of coefficient spans under a section

No finite-dimensionality assumption is needed. The inverse of a lift
differs from the lift of the inverse by a coefficient unit.
-/

namespace GI.Position.UnitSection

variable {S R : Type*} [Group S] [Ring R] (D : UnitSection S R)

theorem inverse_lift (g : S) :
    ∃ a : D.B, (↑(D.s g)⁻¹ : R) = (D.s g⁻¹).val * (a : R) := by
  obtain ⟨u,h⟩ := D.defect g g⁻¹
  rw [mul_inv_cancel,D.unital,Units.val_one,one_mul] at h
  refine ⟨↑u⁻¹,?_⟩
  apply Units.inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, h]
  exact congrArg Subtype.val u.mul_inv

theorem conjugate_term {L : Subgroup S} {g l : S} (h : g⁻¹*l*g ∈ L) (a : D.B) :
    (↑(D.s g)⁻¹ : R) * ((D.s l).val * (a : R)) * (D.s g).val ∈ D.span L := by
  obtain ⟨b,hb⟩ := D.inverse_lift g
  obtain ⟨c,hc⟩ := D.product g⁻¹ l b a
  obtain ⟨d,hd⟩ := D.product (g⁻¹*l) g c 1
  rw [Subring.coe_one,mul_one] at hd
  rw [hb,hc,hd]
  exact D.term h d

theorem conjugate_span {L K : Subgroup S} {g : S} (h : ∀ l ∈ L, g⁻¹*l*g ∈ K)
    {b : R} (hb : b ∈ D.span L) :
    (↑(D.s g)⁻¹ : R) * b * (D.s g).val ∈ D.span K := by
  induction hb using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨l,hl,a,rfl⟩ := hx
    exact D.conjugate_term (h _ hl) a
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,add_mul]; exact (D.span _).add_mem hx hy
  | neg x _ hx => rw [mul_neg,neg_mul]; exact (D.span _).neg_mem hx

end GI.Position.UnitSection
