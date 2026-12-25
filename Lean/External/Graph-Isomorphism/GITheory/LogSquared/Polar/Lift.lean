module

public import GITheory.LogSquared.Polar.Mate

@[expose] public section

/-!
# Compatibility of the change of scale with twisted congruence
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)

theorem extend_inv (D : Block F l k) (g : SL(k,F)) :
    (extend D g)⁻¹ = extend D g⁻¹ := by
  symm
  rw [eq_inv_iff_mul_eq_one]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul,extend_val D g,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,apply_put,Matrix.mul_assoc D.put g⁻¹.val,
    Matrix.mul_sub,← SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.mul_one,
    SpecialLinearGroup.coe_one,extend_val]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one]
  abel

theorem extend_mate (D : Block F l k) (g : SL(k,F)) :
    mate σ (extend D g) = extend (opposite σ D) (mate σ g) := by
  apply Subtype.ext
  rw [mate_val,extend_inv,extend_val,adj_add,adj_mul,adj_mul,adj_sub,adj_one,adj_one,
    extend_val,mate_val,Matrix.mul_assoc (opposite σ D).put]
  rfl

def insertAt (P : Rect F l k) : Square F k →+ Square F l where
  toFun X := P * X * adj σ P
  map_zero' := by rw [Matrix.mul_zero,Matrix.zero_mul]
  map_add' := by intro X Y; rw [Matrix.mul_add,Matrix.add_mul]

theorem insertAt_val (P : Rect F l k) (X : Square F k) :
    insertAt σ P X = P * X * adj σ P := rfl

theorem scale_congr (D : Block F l k) (g : SL(k,F)) (X : Square F k) :
    insertAt σ D.put (g.val * X * adj σ g.val) =
      (extend D g).val * insertAt σ D.put X * adj σ (extend D g).val := by
  have ha := congrArg (adj σ) (apply_put D g)
  rw [adj_mul,adj_mul] at ha
  rw [insertAt_val,insertAt_val,← Matrix.mul_assoc (extend D g).val,
    ← Matrix.mul_assoc (extend D g).val,apply_put]
  simp only [Matrix.mul_assoc,ha]

end GI.LogSquared.Polar
