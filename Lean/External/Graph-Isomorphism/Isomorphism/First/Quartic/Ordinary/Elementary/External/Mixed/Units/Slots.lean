module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Conjugacy

@[expose] public section

/-!
# The four coefficient blocks of the two-copy algebra

The outer index specifies the row, the middle index the column
and the innermost one the coefficient of the original algebra basis.
This order is the one used to enumerate the ambient matrix basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

namespace Job

def order (m : ℕ) : Fin 2 × Fin 2 × Fin m ≃ Fin (2 * (2 * m)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

variable (x : Job)

abbrev mat := Square x.A
abbrev ambient := ambientBasis x.a
abbrev tests := (Coordinates.fromBasis x.ambient).tests
abbrev matrix (M : x.mat) := Elimination.row x.tests M
abbrev slot (i j : Fin 2) (k : Fin x.m) := order x.m (i,j,k)

theorem coord (i j : Fin 2) (k : Fin x.m) :
    x.ambient.coord (x.slot i j k) =
      (x.a.coord k).comp (Matrix.entryLinearMap (ZMod x.p) x.A i j) := by
  apply x.ambient.ext
  intro t
  obtain ⟨⟨r,s,l⟩,rfl⟩ := (order x.m).surjective t
  have h : x.ambient (order x.m (r,s,l)) = Matrix.single r s (x.a l) := by
    change ((x.a.matrix (Fin 2) (Fin 2)).reindex (order x.m)) _ = _
    rw [Basis.reindex_apply,Equiv.symm_apply_apply,Basis.matrix_apply]
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,LinearMap.comp_apply,
    Matrix.entryLinearMap_apply,h]
  by_cases hr : r = i
  · subst r
    by_cases hs : s = j
    · subst s
      simp [slot,Basis.coord_apply,Finsupp.single_apply]
    · rw [Matrix.single_apply_of_col_ne _ _ hs,map_zero]
      simp [slot,hs]
  · rw [Matrix.single_apply_of_row_ne hr,map_zero]
    simp [slot,hr]

theorem halves (n : ℕ) :
    List.finRange (2*n) =
      (List.finRange n).map (fun k => finProdFinEquiv ((0 : Fin 2),k)) ++
      (List.finRange n).map (fun k => finProdFinEquiv ((1 : Fin 2),k)) := by
  apply List.ext_getElem
  · simp only [List.length_append,List.length_map,List.length_finRange,two_mul]
  intro k hk hk'
  by_cases h : k < n
  · rw [List.getElem_append_left (by simpa using h)]
    apply Fin.ext
    simp [finProdFinEquiv]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h)]
    apply Fin.ext
    simp [finProdFinEquiv,Nat.sub_add_cancel (Nat.le_of_not_lt h)]

def block (i j : Fin 2) :=
  x.d.tests.map (fun t => t.comp (Matrix.entryLinearMap (ZMod x.p) x.A i j))

theorem layout :
    x.tests = (x.block 0 0 ++ x.block 0 1) ++ (x.block 1 0 ++ x.block 1 1) := by
  change (List.finRange (2 * (2 * x.m))).map x.ambient.coord = _
  rw [halves (2 * x.m),halves x.m]
  simp only [List.map_append,List.map_map,Function.comp_def]
  simp only [block,d,Coordinates.fromBasis,List.map_map,Function.comp_def]
  have h (i j : Fin 2) (k : Fin x.m) :
      x.ambient.coord (finProdFinEquiv (i,finProdFinEquiv (j,k))) =
        (x.a.coord k).comp (Matrix.entryLinearMap (ZMod x.p) x.A i j) :=
    x.coord i j k
  simp only [h]

end Job


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
