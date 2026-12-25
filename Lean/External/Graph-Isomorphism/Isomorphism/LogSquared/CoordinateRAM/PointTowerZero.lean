module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerReduce

@[expose] public section

/-! # Eliminate a zero row and isolate a unit pivot without changing later rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]


theorem ignores_zero (xs : List V) (cs : List (V →ₗ[F] F)) :
    echelon (0 :: xs) cs = echelon xs cs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    have find : (0 :: xs).find? (fun x => decide (c x ≠ 0)) =
        xs.find? (fun x => decide (c x ≠ 0)) := by simp
    have keep : projectRows c (0 :: xs) = 0 :: projectRows c xs := by
      unfold projectRows
      rw [find]
      split <;> simp
    rw [echelon,echelon,find,keep]
    simp only [ih]

theorem unit_pivot (c : V →ₗ[F] F) (cs : List (V →ₗ[F] F)) (v : V) (ys : List V)
    (h : c v = 1) (t : ∀ y ∈ ys, c y = 0) :
    echelon (v :: ys) (c :: cs) = v :: echelon ys cs := by
  have find : (v :: ys).find? (fun x => decide (c x ≠ 0)) = some v := by simp [h]
  have keep : projectRows c (v :: ys) = 0 :: ys := by
    rw [projectRows,find]
    simp only [List.map_cons,h,inv_one,one_smul,sub_self,List.cons.injEq,true_and]
    exact (List.map_congr_left (g := id) fun y hy => by simp [t y hy]).trans (List.map_id _)
  rw [echelon,find,keep]
  simp only [ignores_zero]

theorem no_step (xs : List V) (cs : List (V →ₗ[F] F)) (x : V)
    (h : ∀ c ∈ cs, c x = 0) : reduceRows xs cs x = x := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    rw [reduceRows,LinearMap.comp_apply,strip_fixed _ _ _ (h _ (by simp))]
    exact ih _ fun d hd => h d (by simp [hd])

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
