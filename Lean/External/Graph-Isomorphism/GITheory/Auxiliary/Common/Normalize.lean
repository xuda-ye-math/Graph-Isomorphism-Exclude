module

public import GITheory.Auxiliary.Common.Kernel

@[expose] public section

/-!
# Normalization of the whole kernel algebra

Unit conjugation preserves the coefficient algebra, including its
nonunits. This passes to the physical kernel, its image, and every
intersection of that image with a restricted history.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G : Type*} [Group G] (A : Side F G V)

theorem conjugate (t : A.Pair) {c : RowEnd F V} (hc : c ∈ A.coeff) :
    (A.matrix t).val * c * ((A.matrix t)⁻¹).val ∈ A.coeff := by
  obtain ⟨g,u⟩ := t
  let w := (extend u).val*c*((extend u)⁻¹).val
  have hw : w ∈ A.coeff :=
    A.coeff.mul_mem (A.coeff.mul_mem (extend_mem _) hc) (extend_mem u⁻¹)
  have he : (A.matrix (g,u)).val*c*((A.matrix (g,u))⁻¹).val =
      (A.action g).val*w*((A.action g)⁻¹).val := by
    rw [A.eval,mul_inv_rev,Units.val_mul,Units.val_mul]
    simp only [w,mul_assoc]
  rw [he,A.commute g _ hw,mul_assoc,Units.mul_inv,mul_one]
  exact hw

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)

namespace Supports

variable {R A} (s : R.Supports A)
  {p : Mˣ} {t : A.Pair} {g : G} {a : M}

include s in
theorem conjugates (hp : R.Rel A t p) (ha : a ∈ R.kernel A) :
    p.val * a * (p⁻¹).val ∈ R.kernel A := by
  obtain ⟨d,hd,hpd⟩ := s.represent hp
  obtain ⟨e,he,hpe⟩ := s.represent (s.inverse hp)
  obtain ⟨c,hc,rfl⟩ := (R.kernel_iff _ _).mp ha
  refine (R.kernel_iff _ _).mpr ⟨d*c*e,?_,?_⟩
  · rw [Subalgebra.coe_mul,Subalgebra.coe_mul,hd,he,map_inv]
    exact conjugate A t hc
  · rw [map_mul,map_mul,hpd,hpe]

include s in
theorem normalizes [Finite M] {C : Subalgebra F M} (hp : R.Label A g p)
    (hc : p.val ∈ C) (ha : a ∈ R.kernel A ⊓ C) :
    p.val * a * (p⁻¹).val ∈ R.kernel A ⊓ C := by
  obtain ⟨u,hu⟩ := hp
  exact ⟨s.conjugates hu ha.1,C.mul_mem (C.mul_mem hc ha.2) (inverse_mem C hc)⟩

end Supports

end Regular

end GI.Auxiliary.Common
