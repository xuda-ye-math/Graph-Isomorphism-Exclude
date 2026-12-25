module

public import GITheory.LogSquared.Dense.Block

@[expose] public section

/-!
# Rectangles in a subgroup multiply along a three-block path
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

namespace Block
variable {A : Block F n a} {B : Block F n b} {C : Block F n c}
    (H : Subgroup SL(n,F))

def allowed (h : B.get * A.put = 0) : AddSubgroup (Rect F a b) where
  carrier := {X | shear h X ∈ H}
  zero_mem' := by simp only [Set.mem_ofPred_eq,shear_zero,H.one_mem]
  add_mem' := by
    intro X Y hx hy
    change shear h (X+Y) ∈ H
    rw [shear_add]
    exact H.mul_mem hx hy
  neg_mem' := by
    intro X hx
    change shear h (-X) ∈ H
    apply (H.mul_mem_cancel_left (show shear h X ∈ H from hx)).mp
    rw [← shear_add,add_neg_cancel,shear_zero]
    exact H.one_mem

theorem shear_product (h : B.get * A.put = 0) (k : C.get * B.put = 0)
    (l : C.get * A.put = 0) (X : Rect F a b) (Y : Rect F b c) :
    shear h X * shear k Y = (shear k Y * shear h X) * shear l (X*Y) := by
  apply Subtype.ext
  change (shear h X).val * (shear k Y).val =
    ((shear k Y).val * (shear h X).val) * (shear l (X*Y)).val
  simp only [shear_val,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    compose,orthogonal _ _ _ _ l,orthogonal _ _ _ _ h,add_zero]
  ac_rfl

theorem bracket {h : B.get * A.put = 0} {k : C.get * B.put = 0}
    (l : C.get * A.put = 0) {X : Rect F a b} {Y : Rect F b c}
    (hx : X ∈ allowed H h) (hy : Y ∈ allowed H k) : X*Y ∈ allowed H l := by
  change shear h X ∈ H at hx
  change shear k Y ∈ H at hy
  change shear l (X*Y) ∈ H
  apply (H.mul_mem_cancel_left (H.mul_mem hy hx)).mp
  rw [← shear_product]
  exact H.mul_mem hx hy

end Block
end GI.LogSquared.Dense
