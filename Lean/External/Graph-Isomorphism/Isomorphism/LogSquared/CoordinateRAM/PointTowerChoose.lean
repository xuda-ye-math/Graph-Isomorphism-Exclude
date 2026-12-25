module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerZero

@[expose] public section

/-! # On a reduced list suffix independence keeps precisely the nonzero pivot rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]


theorem choose_step (c : V →ₗ[F] F) (cs : List (V →ₗ[F] F)) (v : V) (ys : List V)
    (h : v = 0 ∨ c v = 1) (t : ∀ y ∈ ys, c y = 0)
    (ih : echelon ys cs = select F ys) :
    echelon (v :: ys) (c :: cs) = select F (v :: ys) := by
  have m : rowSpan F ys ≤ c.ker := by
    rw [rowSpan,Submodule.span_le]
    exact fun y hy => LinearMap.mem_ker.mpr (t y hy)
  rw [select_cons]
  rcases h with rfl | hv
  · rw [ite_eq_left (Submodule.zero_mem _),ignores_zero,echelon,projectRows,
      (no_pivot c ys).mpr m]
    exact ih
  · have ne : v ∉ rowSpan F ys := fun e =>
      one_ne_zero (hv.symm.trans (LinearMap.mem_ker.mp (m e)))
    rw [ite_eq_right ne,unit_pivot c cs v ys hv t,ih]

variable {n : ℕ} (a : Basis (Fin n) F V)

def axes (xs : List V) (is : List (Fin n)) : List V :=
  is.map fun i => a i - reduceRows xs (is.map a.coord) (a i)

theorem rest (xs : List V) (i : Fin n) (is : List (Fin n)) (hi : i ∉ is) :
    axes a xs (i :: is) =
    (a i - reduceRows xs ((i :: is).map a.coord) (a i)) ::
      axes a (projectRows (a.coord i) xs) is := by
  unfold axes
  rw [List.map_cons]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro j hj
  have e : a.coord i (a j) = 0 := by
    simp [Basis.coord_apply,Basis.repr_self,show j ≠ i from by rintro rfl; contradiction]
  rw [List.map_cons,reduceRows,LinearMap.comp_apply,strip_fixed _ _ _ e]

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
