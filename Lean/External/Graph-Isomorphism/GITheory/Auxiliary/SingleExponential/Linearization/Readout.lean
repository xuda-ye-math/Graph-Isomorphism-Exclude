module

public import GITheory.Auxiliary.SingleExponential.Linearization.CommonMatrix
public import GITheory.Auxiliary.SingleExponential.Refinement.Reader

@[expose] public section

/-!
# Reading successive side restrictions on the same form space

Only matrices preserving the embedded ring need to act there by
right multiplication. On this domain evaluation at one sends
products to products in the original order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

open GI.Auxiliary.SingleExponential.Refinement GI.Position.Batches

def preserves (m : A.ambient) := ∀ z : W,
  m.unop (A.copy z) = A.copy (z * A.read m)

theorem read_one : A.read 1 = 1 := A.read_copy 1

theorem read_product {x y : A.ambient} (hx : A.preserves x) (hy : A.preserves y) :
    A.preserves (x*y) ∧ A.read (x*y) = A.read x * A.read y := by
  have e : A.read (x*y) = A.read x * A.read y := by
    change ((x*y).unop (A.copy 1)).val A.point = _
    rw [row_mul,hx,hy,one_mul,read_copy]
  refine ⟨fun z => ?_,e⟩
  rw [row_mul,hx,hy,e,mul_assoc]

namespace Action

variable {A} {H G : Type*} [Group H] [Group G] {T : A.Action H}

namespace Over

variable (D : T.Over G)

variable [Finite A.ambient]

def reader : Reader D.family W where
  read := A.read
  seen := A.preserves
  coeff := by
    rintro _ ⟨c,rfl⟩ z
    change (A.coeff c).unop (A.copy z) = A.copy (z * A.read (A.coeff c))
    rw [A.coeff_copy,A.read_coeff]
  allowed _ _ e := D.on_ring e
  one := A.read_one
  mul := A.read_product
  faithful := A.read_injective

theorem read_unit (g : H) : D.reader.unit (D.permits g) = T.residue g :=
  Units.ext (T.read g)

end Over
end Action

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
