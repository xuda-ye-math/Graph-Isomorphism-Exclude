module

public import GITheory.Auxiliary.Residue.Products

@[expose] public section

/-!
# The opposite side in ordinary multiplication order

Unop followed by inversion is a group homomorphism on units.
Normalization allows us to pass the linear span from the opposite
algebra back to the original one.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open GI.Auxiliary.Common GI.Auxiliary.Projection MulOpposite

theorem Normalizes.unop {C : Subalgebra F Mᵐᵒᵖ} {u : Mᵐᵒᵖˣ} (h : Normalizes C u) :
    Normalizes C.unop (back u) := by
  constructor
  · intro x hx
    change ((u⁻¹).val * (op x * u.val)) ∈ C
    rw [← mul_assoc]
    exact h.backward _ hx
  · intro x hx
    change (u.val * (op x * (u⁻¹).val)) ∈ C
    rw [← mul_assoc]
    exact h.forward _ hx

theorem Spanning.unop {C : Subalgebra F Mᵐᵒᵖ} (h : Spanning C) : Spanning C.unop := by
  have ht : Submodule.span F (translates C) ≤
      (Submodule.span F (translates C.unop)).comap (opLinearEquiv F).symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,u,hu,rfl⟩
    let x : C.unop := ⟨a.val.unop,a.property⟩
    exact Submodule.subset_span ⟨hu.unop.change x,_,hu.unop,(hu.unop.commute x).symm⟩
  exact top_unique fun y _ => ht (h.ge (Submodule.mem_top (x := op y)))

namespace Family

variable (E : Family F G Mᵐᵒᵖ) [Finite M] [Finite Mᵐᵒᵖ]

def reverse : Family F G M where
  coeff := E.coeff.unop
  lift g := (back (E.lift g))⁻¹
  normal g := (E.normal g).unop.inverse
  one := inverse_mem E.coeff E.one
  factor g h := by
    have ht := inverse_mem E.coeff (E.factor g h)
    rw [mul_inv_rev,inv_inv,mul_inv_rev] at ht
    rw [inv_inv]
    exact ht

theorem reverse_iff (g : G) (u : Mˣ) :
    E.reverse.allows g u ↔ E.allows g (turn u⁻¹) := by
  change (u * (back (E.lift g))⁻¹⁻¹).val ∈ E.coeff.unop ↔
    (turn u⁻¹ * (E.lift g)⁻¹).val ∈ E.coeff
  rw [inv_inv]
  constructor
  · intro h
    have ht := inverse_mem E.coeff.unop (t := u * back (E.lift g)) h
    rw [mul_inv_rev] at ht
    exact ht
  · intro h
    have ht := inverse_mem E.coeff (t := turn u⁻¹ * (E.lift g)⁻¹) h
    rw [mul_inv_rev,inv_inv] at ht
    exact ht

end Family

end GI.Auxiliary.Residue
