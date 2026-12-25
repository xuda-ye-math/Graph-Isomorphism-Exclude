module

public import GIReduce.Bound.LogSquared.Central.Chain
public import GIReduce.Bound.LogSquared.Chief.Build
public import GIReduce.Vector.Affine.Induced.Price

@[expose] public section

/-!
# A polynomial domain for the induced comparison

The full action on each block uses the compact representation of
all its normal layers. Both the diagonal and the subsequent scalar
tests fit the short domain before the string exponent is applied.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.LogSquaredBudget (domain domain_two)

theorem plus {x y m a b : ℕ} (hm : 2 ≤ m) (hx : x ≤ m^a) (hy : y ≤ m^b) :
    x+y ≤ m^(a+b+1) := by
  have ha := hx.trans (Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_add_right a b))
  have hb := hy.trans (Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_add_left b a))
  rw [pow_succ]
  exact (Nat.add_le_add ha hb).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hm))

def degree (k : ℕ) := k + (k + (k*2 + (k*6 + ShortClass.degreePower + 1)))

variable [DecidableEq P] {s : ℕ} (C : Compact N r) (h : N.Envelope k s)

include h in
theorem packed :
    C.val.packed.size ≤ domain d s ^ (k*2 + (k*6 + ShortClass.degreePower + 1)) := by
  have hd : d ≤ domain d s := (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hn := (N.dimension_le h.card).trans (Nat.pow_le_pow_left (Chief.log_domain d s) k)
  have hc := C.val.last.smaller.trans hn
  have ht := C.val.packed.charge.trans (C.val.last.child.action.slotDegree_le _)
  rw [← C.val.last.child.dimension_eq] at ht
  have hx := Nat.lt_two_pow_self.le.trans ht
  rw [pow_add,pow_mul _ k]
  apply C.property.trans
  refine Nat.mul_le_mul (hx.trans (Nat.pow_le_pow_left hc 2)) ?_
  apply plus (domain_two d s)
  · rw [pow_mul]
    exact Nat.pow_le_pow_left hc _
  exact Nat.pow_le_pow_left hd _

include h in
theorem short : C.val.width ≤ Listed.limit d s (degree k) := by
  have hn := (N.dimension_le h.card).trans (Nat.pow_le_pow_left (Chief.log_domain d s) k)
  have ht := C.val.last.bound.trans hn
  rw [Chain.width,Listed.limit,degree]
  apply plus (domain_two d s) ht
  rw [pow_add]
  exact Nat.mul_le_mul ht (packed C h)

include h in
omit [DecidableEq P] in
theorem scalar : max 1 d * N.dimension ≤ Listed.limit d s k := by
  have hn := (N.dimension_le h.card).trans (Nat.pow_le_pow_left (Chief.log_domain d s) k)
  have hd : d+2 ≤ domain d s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Listed.limit,pow_succ']
  exact Nat.mul_le_mul (by omega) hn

end GI.LogSquared.Central
