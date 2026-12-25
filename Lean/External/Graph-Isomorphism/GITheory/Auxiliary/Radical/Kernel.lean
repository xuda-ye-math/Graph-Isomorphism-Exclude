module

public import GITheory.Auxiliary.Radical.Transport

@[expose] public section

/-!
# Vanishing of the shifted cocycle on matched coefficients

No spanning property of the unit group is used. Multiplication by
the matched residue on the left clears the inverse of B.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable (g h : L.motions)

def internal := (L.P g).val ∈ L.first ∧ (L.B g).val ∈ L.second

variable (k : L.internal g)

def coeff : L.matched := ⟨((L.P g).val,(L.B g).val),k.1,k.2,L.agree g⟩

theorem clear (x : L.V) :
    L.onLeft (L.coeff g k) (L.act g x) = L.onRight (L.coeff g k) x := by
  obtain ⟨y,rfl⟩ := L.repr x
  rw [act_cls,onLeft_cls,onRight_cls]
  change L.cls (L.pre (L.P g).val _) = L.cls (L.post (L.B g).val y)
  rw [L.pre_eq (L.project (L.agree g)),← L.post_eq (L.project (L.agree g))]
  apply congrArg L.cls
  apply Subtype.ext
  rw [pre_val,raw_val,post_val,mul_assoc,Units.mul_inv_cancel_left]

theorem clear_offset : L.onLeft (L.coeff g k) (L.offset g) = L.delta (L.coeff g k) := by
  change L.cls (L.pre (L.P g).val (L.defect g)) = L.cls _
  rw [L.pre_eq (L.project (L.agree g))]
  apply congrArg L.cls
  apply Subtype.ext
  change (L.B g).val * (L.defect g).val = (L.P g).val - (L.B g).val
  rw [defect_val,mul_sub,Units.mul_inv_cancel_left,mul_one]

include k in
theorem internal_inv [Finite M] : L.internal g⁻¹ := by
  unfold internal
  rw [map_inv,map_inv]
  exact ⟨GI.Auxiliary.Projection.inverse_mem _ k.1,GI.Auxiliary.Projection.inverse_mem _ k.2⟩

include k in
theorem internal_zero [Finite M] {w : L.V} (hw : L.linear w = L.delta) :
    L.shifted g w = 0 := by
  let r := L.coeff g k
  have he : L.onLeft r (L.shifted g w) = 0 := by
    have ht : L.onLeft r w - L.onRight r w = L.delta r := LinearMap.congr_fun hw r
    change L.onLeft (L.coeff g k) (L.shifted g w) = 0
    rw [shifted,map_sub,map_add,L.clear g k,L.clear_offset g k]
    exact sub_eq_zero.mpr ((eq_sub_iff_add_eq'.mp ht.symm))
  let t := L.coeff g⁻¹ (L.internal_inv g k)
  have hi : t*r = 1 := by
    apply Subtype.ext
    change (((L.P g⁻¹).val * (L.P g).val), (L.B g⁻¹).val * (L.B g).val) = (1,1)
    rw [map_inv,map_inv,Units.inv_mul,Units.inv_mul]
  have ht := congrArg (L.onLeft t) he
  rw [map_zero] at ht
  change (L.onLeft t * L.onLeft r) _ = _ at ht
  rw [← L.onLeft_mul,hi] at ht
  simpa only [show L.onLeft 1 = 1 by simpa using L.scalar_left 1, one_apply_eq_self] using ht

end Layer

end GI.Auxiliary.Radical
