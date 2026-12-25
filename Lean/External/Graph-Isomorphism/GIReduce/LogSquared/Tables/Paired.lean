module

public import GIReduce.LogSquared.Tables.Half
public import GITheory.LogSquared.Polar.Middle

@[expose] public section

/-!
# A simultaneous column and row action for the special linear cover
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Dense Matrix
open scoped MatrixGroups

variable {F : Type} [Field F] {m k n B E r : ℕ}

abbrev PairSpace (F : Type) (m : ℕ) := (Fin m → F) × (Fin m → F)

def paired (F : Type) [Field F] (m : ℕ) : RightAction SL(m,F) (PairSpace F m) where
  act z g := ((g⁻¹).val *ᵥ z.1, z.2 ᵥ* g.val)
  act_one z := by simp
  act_mul z g h := by
    simp only [_root_.mul_inv_rev,Matrix.SpecialLinearGroup.coe_mul,mulVec_mulVec,vecMul_vecMul]

theorem paired_iff (z : PairSpace F m) (g : SL(m,F)) :
    (paired F m).act z g = z ↔ g.val *ᵥ z.1 = z.1 ∧ z.2 ᵥ* g.val = z.2 := by
  change ((g⁻¹).val *ᵥ z.1, z.2 ᵥ* g.val) = z ↔ _
  rw [Prod.ext_iff]
  apply and_congr_left'
  constructor
  · intro h
    conv => lhs; arg 2; rw [← h]
    rw [mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,
      one_mulVec]
  · intro h
    have he := congrArg (fun v => (g⁻¹).val *ᵥ v) h
    rw [mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,
      one_mulVec] at he
    exact he.symm

def markers (Q : Rect F m m) : List (PairSpace F m) :=
  (List.finRange m).map fun j => (fun i => Q i j, Q j)

theorem markers_iff [DecidableEq F] (Q : Rect F m m) (g : SL(m,F)) :
    g ∈ (fixed (paired F m) (markers Q)).group ↔ g.val * Q = Q ∧ Q * g.val = Q := by
  rw [fixed_iff]
  simp only [markers,List.forall_mem_map,List.mem_finRange,forall_const,paired_iff]
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j => congrFun (h j).1 i,Matrix.ext fun i j => congrFun (h i).2 j⟩
  exact fun h j => ⟨funext fun i => congrArg (fun M : Rect F m m => M i j) h.1,
    congrArg (fun M : Rect F m m => M j) h.2⟩

end GI.LogSquared.Star.Residual
