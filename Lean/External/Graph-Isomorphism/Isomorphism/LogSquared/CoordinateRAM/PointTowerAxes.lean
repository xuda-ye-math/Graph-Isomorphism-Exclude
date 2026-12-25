module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerChoose

@[expose] public section

/-! # Canonical extension rows can be selected by span tests on strict suffixes -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]


variable {n : ℕ} (a : Basis (Fin n) F V)

theorem first_axis (xs : List V) (i : Fin n) (is : List (Fin n)) (hi : i ∉ is) :
    let v := a i - reduceRows xs ((i :: is).map a.coord) (a i)
    v = 0 ∨ a.coord i v = 1 := by
  by_cases h : rowSpan F xs ≤ (a.coord i).ker
  · left
    have e : stripPivot (a.coord i) xs (a i) = a i := by
      rw [stripPivot,(no_pivot _ _).mpr h]
      rfl
    rw [List.map_cons,reduceRows,LinearMap.comp_apply,e]
    apply sub_eq_zero.mpr
    symm
    apply no_step
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simp [Basis.coord_apply,Basis.repr_self,show i ≠ j from by rintro rfl; contradiction]
  · right
    obtain ⟨w,hw,he⟩ := Set.not_subset.mp h
    have t := active xs [] (is.map a.coord) (a.coord i) w (a i) hw (by simp)
      (fun e => he (LinearMap.mem_ker.mpr e))
    rw [List.nil_append] at t
    rw [List.map_cons,map_sub,t,sub_zero]
    simp [Basis.coord_apply]

theorem choose_axes (xs : List V) (is : List (Fin n)) (nd : is.Nodup) :
    echelon (axes a xs is) (is.map a.coord) = select F (axes a xs is) := by
  induction is generalizing xs with
  | nil => simp [axes,select,echelon]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
    rw [rest a xs i is hi,List.map_cons]
    refine choose_step _ _ _ _ (first_axis a xs i is hi) ?_ (ih _ ht)
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact ((project_mem xs (a.coord i) _).mp
      (sub_reduceRows (projectRows (a.coord i) xs) (is.map a.coord) (a j))).2

theorem choose_canonical (xs : List V) :
    canonicalBasisRows xs a = select F (canonicalRows xs a) := by
  simpa only [canonicalBasisRows,basisRows,canonicalRows,List.map_map,Function.comp_def,
    LinearMap.sub_apply,LinearMap.id_apply,axes] using
    choose_axes a xs (List.finRange n) (List.nodup_finRange n)

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
