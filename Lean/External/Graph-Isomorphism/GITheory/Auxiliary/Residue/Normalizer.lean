module

public import GITheory.Auxiliary.Residue.Invariant

@[expose] public section

/-!
# Translating a coefficient radical by normalized units

Both inclusions are recorded so that the restriction of conjugation
has a specified inverse, including over an infinite coefficient ring.
An isomorphism of rings preserves the Jacobson radical.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

structure Normalizes (C : Subalgebra F M) (u : Mˣ) : Prop where
  forward : ∀ x ∈ C, u.val*x*(u⁻¹).val ∈ C
  backward : ∀ x ∈ C, (u⁻¹).val*x*u.val ∈ C

namespace Normalizes

variable {C : Subalgebra F M} {u : Mˣ} (h : Normalizes C u)

include h in
theorem inverse : Normalizes C u⁻¹ := ⟨h.backward,h.forward⟩

def change : C ≃+* C where
  toFun x := ⟨_,h.forward x.val x.property⟩
  invFun x := ⟨_,h.backward x.val x.property⟩
  left_inv x := Subtype.ext (show (u⁻¹).val*(u.val*x.val*(u⁻¹).val)*u.val = x.val by
    simp only [mul_assoc,Units.inv_mul,mul_one,Units.inv_mul_cancel_left])
  right_inv x := Subtype.ext (show u.val*((u⁻¹).val*x.val*u.val)*(u⁻¹).val = x.val by
    simp only [mul_assoc,Units.mul_inv,mul_one,Units.mul_inv_cancel_left])
  map_mul' x y := Subtype.ext (show u.val*(x.val*y.val)*(u⁻¹).val =
      (u.val*x.val*(u⁻¹).val)*(u.val*y.val*(u⁻¹).val) by
    simp only [mul_assoc,Units.inv_mul_cancel_left])
  map_add' x y := Subtype.ext (show u.val*(x.val+y.val)*(u⁻¹).val =
      u.val*x.val*(u⁻¹).val + u.val*y.val*(u⁻¹).val by rw [mul_add,add_mul])

theorem commute (x : C) : u.val*x.val = (h.change x).val*u.val := by
  change _ = u.val*x.val*(u⁻¹).val*u.val
  rw [mul_assoc,Units.inv_mul,mul_one]

end Normalizes

theorem radical_image {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    {x : A} (hx : x ∈ Ring.jacobson A) : e x ∈ Ring.jacobson B := by
  have h : Ideal.map e.toRingHom (Ring.jacobson A) = Ring.jacobson B := by
    rw [← Ideal.jacobson_bot,Ideal.map_jacobson_of_bijective e.bijective,Ideal.map_bot,
      Ideal.jacobson_bot]
  exact h.le (Ideal.mem_map_of_mem _ hx)

theorem semisimple_of_zero {A : Type*} [Ring A] [IsArtinianRing A]
    (h : Ring.jacobson A = ⊥) : IsSemisimpleRing A := by
  let q := Ideal.Quotient.mk (Ring.jacobson A)
  have hi : Function.Injective q := (RingHom.injective_iff_ker_eq_bot q).mpr (Ideal.mk_ker.trans h)
  let e := RingEquiv.ofBijective q ⟨hi,Ideal.Quotient.mk_surjective⟩
  exact e.symm.isSemisimpleRing

end GI.Auxiliary.Residue
