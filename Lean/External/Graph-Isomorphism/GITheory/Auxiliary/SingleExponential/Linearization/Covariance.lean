module

public import GITheory.Auxiliary.SingleExponential.Linearization.Representation

@[expose] public section

/-!
# Covariance and the kernel

On the embedded residue ring the operator is right multiplication
by the actual residue. A kernel lift is determined by that residue on
the entire space of forms.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

namespace Action

variable {A} {H : Type*} [Group H] (T : A.Action H)

open GI.Position.Batches

theorem undo (g : H) (x : U) : T.move g⁻¹ (T.move g x) = x := by
  rw [← T.mul,mul_inv_cancel,T.one]

theorem untwist (g : H) (c : C) : T.twist g⁻¹ (T.twist g c) = c := by
  apply Subtype.ext
  have e := T.commute_inv g (T.twist g c)
  rw [← T.commute] at e
  exact (Units.mul_left_inj _).mp e

theorem transport (g : H) (x : U) :
    A.embed x * (T.matrix g).val = (T.matrix g).val * A.embed (T.move g x) := by
  apply row_ext
  intro f
  rw [row_mul,row_mul,A.embed_apply,A.embed_apply]
  change T.transform g (A.copy (f.val x)) = A.copy ((T.transform g f).val (T.move g x))
  rw [T.transform_copy,T.apply,T.undo]

theorem conjugate (g : H) (c : C) :
    A.coeff c * (T.matrix g).val = (T.matrix g).val * A.coeff (T.twist g c) := by
  apply A.equal
  intro f x
  rw [row_mul,row_mul,A.coeff_apply]
  change (T.transform g ((A.coeff c).unop f)).val x =
    (T.transform g f).val (A.left (T.twist g c) x)
  rw [T.apply,T.apply,A.coeff_apply,T.first,T.untwist]

theorem conjugate_eq (g : H) (c : C) :
    ((T.matrix g)⁻¹).val * A.coeff c * (T.matrix g).val = A.coeff (T.twist g c) := by
  rw [mul_assoc,T.conjugate,Units.inv_mul_cancel_left]

theorem normalizes (g : H) : Normalizes A.coeff.range (T.matrix g) where
  forward := by
    rintro _ ⟨c,rfl⟩
    refine ⟨T.twist g⁻¹ c,?_⟩
    have e := (T.conjugate_eq g⁻¹ c).symm
    rw [map_inv,inv_inv] at e
    exact e
  backward := by
    rintro _ ⟨c,rfl⟩
    exact ⟨T.twist g c,(T.conjugate_eq g c).symm⟩

theorem kernel (g : H) (c : C) (hc : c.val = (T.residue g).val)
    (hk : ∀ x, A.left c (T.move g x) = A.post c x) :
    (T.matrix g).val = A.coeff c := by
  apply A.equal
  intro f v
  change (T.transform g f).val v = _
  have e := hk (T.move g⁻¹ v)
  rw [← T.mul,inv_mul_cancel,T.one] at e
  rw [T.apply,A.coeff_apply,e,A.form,hc]

end Action

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
