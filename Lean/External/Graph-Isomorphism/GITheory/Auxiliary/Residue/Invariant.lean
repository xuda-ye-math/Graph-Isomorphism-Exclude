module

public import GITheory.Auxiliary.Residue.Double

@[expose] public section

/-!
# Central summands invariant under the commutant

Right multiplication by a central idempotent is itself in the
commutant. Invariance says one off-diagonal corner is zero.
Regularity gives the other corner, so the double commutant
criterion applies.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Commutant

open Module MulOpposite

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] (C : Subalgebra F M)

variable [IsSemisimpleRing C] [Finite M]

theorem invariant {e : M} (hi : IsIdempotentElem e) (hc : ∀ x, e*x = x*e)
    (h : ∀ t ∈ algebra C, ∀ x, t (x*e) * e = t (x*e)) : e ∈ C := by
  let a : algebra C := ⟨LinearMap.mulRight F e,(criterion C).mpr fun x y _ => by
    change x*y*e = x*e*y
    rw [mul_assoc,← hc,← mul_assoc]⟩
  have ha : IsIdempotentElem (op a) := by
    change op (a*a) = op a
    exact congrArg op (Subtype.ext (LinearMap.ext fun x =>
      show x*e*e = x*e by rw [mul_assoc,hi.eq]))
  have hz (t : (algebra C)ᵐᵒᵖ) : op a * t * op a = op a * t := by
    change op (a * (t.unop*a)) = op (t.unop*a)
    exact congrArg op (Subtype.ext (LinearMap.ext (h _ t.unop.property)))
  have := semisimple C
  apply (right_iff C e).mp
  intro t ht
  exact congrArg Subtype.val
    (congrArg unop (Parts.corner ha hz (op (⟨t,ht⟩ : algebra C))))

end GI.Auxiliary.Residue.Commutant
