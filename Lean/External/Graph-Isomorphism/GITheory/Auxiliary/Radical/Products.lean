module

public import GITheory.Auxiliary.Radical.Matched

@[expose] public section

/-!
# The two regular actions on the radical ideal

Congruence modulo the radical suffices for equality of the actions
modulo the next power. Stability of the larger translation space
will only be required for matched coefficients.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

def pre (a : M) : End F L.U where
  toFun x := ⟨a*x.val,L.I.mul_mem_left _ x.property⟩
  map_add' x y := Subtype.ext (mul_add a x.val y.val)
  map_smul' c x := Subtype.ext (mul_smul_comm c a x.val)

def post (b : M) : End F L.U where
  toFun x := ⟨x.val*b,L.I.mul_mem_right _ x.property⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val b)
  map_smul' c x := Subtype.ext (smul_mul_assoc c x.val b)

theorem pre_val (a : M) (x : L.U) : (L.pre a x).val = a*x.val := rfl
theorem post_val (a : M) (x : L.U) : (L.post a x).val = x.val*a := rfl

theorem pre_lower (a : M) {x : L.U} (hx : x ∈ L.lowerSpace) :
    L.pre a x ∈ L.lowerSpace := L.K.mul_mem_left _ hx

theorem post_lower (a : M) {x : L.U} (hx : x ∈ L.lowerSpace) :
    L.post a x ∈ L.lowerSpace := L.K.mul_mem_right _ hx

theorem pre_zero (a : M) (ha : bar F a = 0) (x : L.U) : L.pre a x ∈ L.Z :=
  L.lower_le (L.left (bar_zero.mp ha) x.property)

theorem post_zero (a : M) (ha : bar F a = 0) (x : L.U) : L.post a x ∈ L.Z :=
  L.lower_le (L.right x.property (bar_zero.mp ha))

theorem cls_eq (x y : L.U) : L.cls x = L.cls y ↔ x-y ∈ L.Z := Submodule.Quotient.eq _

theorem pre_eq {a b : M} (h : bar F a = bar F b) (x : L.U) :
    L.cls (L.pre a x) = L.cls (L.pre b x) := by
  rw [L.cls_eq]
  apply L.lower_le
  change a*x.val-b*x.val ∈ L.K
  rw [← sub_mul]
  exact L.left (bar_eq.mp h) x.property

theorem post_eq {a b : M} (h : bar F a = bar F b) (x : L.U) :
    L.cls (L.post a x) = L.cls (L.post b x) := by
  rw [L.cls_eq]
  apply L.lower_le
  change x.val*a-x.val*b ∈ L.K
  rw [← mul_sub]
  exact L.right x.property (bar_eq.mp h)

theorem diff_mul (r t : L.matched) :
    L.diff (r*t) = L.pre r.val.1 (L.diff t) + L.post t.val.2 (L.diff r) := by
  apply Subtype.ext
  change r.val.1*t.val.1-r.val.2*t.val.2 =
    r.val.1*(t.val.1-t.val.2) + (r.val.1-r.val.2)*t.val.2
  rw [mul_sub,sub_mul,sub_add_sub_cancel]

end Layer

end GI.Auxiliary.Radical
