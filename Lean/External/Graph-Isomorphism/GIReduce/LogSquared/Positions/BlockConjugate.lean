module

public import GIReduce.LogSquared.Positions.BlockOperators

@[expose] public section

/-!
# A normalizing row operator acts by a ring automorphism on the opposite algebra
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Operators
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : Subalgebra F (RowEnd F V))

variable (u : (RowEnd F V)ˣ) (hn : ∀ a : B,
    (↑u⁻¹ : RowEnd F V) * a.val * u.val ∈ B)

include hn in
def conj : B →+* B where
  toFun a := ⟨_,hn a⟩
  map_one' := Subtype.ext (show (↑u⁻¹ : RowEnd F V) * 1 * u.val = 1 by
    rw [mul_one,Units.inv_mul])
  map_mul' a b := by
    apply Subtype.ext
    change (↑u⁻¹ : RowEnd F V) * (a.val*b.val) * u.val =
      (↑u⁻¹ : RowEnd F V) * a.val * u.val * ((↑u⁻¹ : RowEnd F V)*b.val*u.val)
    simp only [mul_assoc,Units.mul_inv_cancel_left]
  map_zero' := Subtype.ext (show (↑u⁻¹ : RowEnd F V) * 0 * u.val = 0 by
    rw [mul_zero,zero_mul])
  map_add' a b := by
    apply Subtype.ext
    change (↑u⁻¹ : RowEnd F V) * (a.val+b.val) * u.val = _
    rw [mul_add,add_mul]
    rfl

theorem conj_injective : Function.Injective (conj B u hn) := by
  intro a b he
  apply Subtype.ext
  exact (u⁻¹.mul_right_inj).mp ((u.mul_left_inj).mp (congrArg Subtype.val he))

variable [Finite V]

def twist : Bᵐᵒᵖ ≃+* Bᵐᵒᵖ :=
  letI := finite B
  RingEquiv.op (RingEquiv.ofBijective (conj B u hn)
    ⟨conj_injective B u hn,Finite.surjective_of_injective (conj_injective B u hn)⟩)

theorem compatible (a : Bᵐᵒᵖ) (v : V) :
    linear u (a • v) = twist B u hn a • linear u v := by
  change (a.unop.val*u.val).unop v =
    (u.val*((↑u⁻¹ : RowEnd F V)*a.unop.val*u.val)).unop v
  rw [← mul_assoc,Units.mul_inv_cancel_left]

end Operators

end Blocks

end Mixed
end GI.LogSquared.Positions
end

