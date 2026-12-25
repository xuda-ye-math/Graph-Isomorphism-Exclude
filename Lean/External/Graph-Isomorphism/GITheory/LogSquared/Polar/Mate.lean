module

public import GITheory.LogSquared.Polar.Twist

@[expose] public section

/-!
# The contragredient block and its split summand
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)

def mate : SL(k,F) →* SL(k,F) where
  toFun g := SpecialLinearGroup.map σ.toRingHom (SpecialLinearGroup.transpose g⁻¹)
  map_one' := by
    apply Subtype.ext
    change adj σ (1 : SL(k,F))⁻¹.val = 1
    rw [inv_one,SpecialLinearGroup.coe_one,adj_one]
  map_mul' g h := by
    apply Subtype.ext
    change adj σ (g*h)⁻¹.val = adj σ g⁻¹.val * adj σ h⁻¹.val
    rw [_root_.mul_inv_rev,SpecialLinearGroup.coe_mul,adj_mul]

theorem mate_val (g : SL(k,F)) : (mate σ g).val = adj σ g⁻¹.val := rfl

theorem mate_twice (hs : Function.Involutive σ) (g : SL(k,F)) :
    mate σ (mate σ g) = g := by
  apply Subtype.ext
  rw [mate_val,← map_inv,mate_val,inv_inv,adj_twice σ hs]

theorem adj_cancel (g : SL(k,F)) : adj σ g.val * (mate σ g).val = 1 := by
  rw [mate_val,← adj_mul,← SpecialLinearGroup.coe_mul,inv_mul_cancel,
    SpecialLinearGroup.coe_one,adj_one]

def opposite (D : Block F l k) : Block F l k where
  put := adj σ D.get
  get := adj σ D.put
  split := by rw [← adj_mul,D.split,adj_one]

def extend (D : Block F l k) (g : SL(k,F)) : SL(l,F) :=
  ⟨1 + D.put * (g.val-1) * D.get,by
    rw [det_one_add_mul_comm,← Matrix.mul_assoc,D.split,Matrix.one_mul,add_sub_cancel,g.property]⟩

theorem extend_val (D : Block F l k) (g : SL(k,F)) :
    (extend D g).val = 1 + D.put * (g.val-1) * D.get := rfl

theorem apply_put (D : Block F l k) (g : SL(k,F)) :
    (extend D g).val * D.put = D.put * g.val := by
  rw [extend_val,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc _ D.get,D.split,
    Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

theorem apply_get (D : Block F l k) (g : SL(k,F)) :
    D.get * (extend D g).val = g.val * D.get := by
  rw [extend_val,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
    D.split,Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]

end GI.LogSquared.Polar
