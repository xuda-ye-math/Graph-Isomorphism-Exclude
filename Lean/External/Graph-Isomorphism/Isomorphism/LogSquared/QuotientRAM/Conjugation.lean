module

public import Isomorphism.LogSquared.QuotientRAM.Digits

@[expose] public section

/-! # Computable conjugation matrices in the elimination basis -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.Quartic.Elimination
open scoped Elementary IsMulCommutative

namespace Abelian
variable {c} (A : Abelian c)

def orbitRow (g : c.group) (j : Fin A.rank) :=
  A.interval.action.act g (A.basis j)

def matrix (g : c.group) :=
  rows A.chart.tests ((List.finRange A.rank).map (A.orbitRow g))

theorem matrix_formula (g : c.group) :
    A.matrix g = Codec.nat.list.list.put ((List.finRange A.rank).map
      fun i => (List.finRange A.rank).map fun j => (A.basis.coord j (A.orbitRow g i)).val) := by
  simp only [matrix,rows,values,chart,Coordinates.fromBasis,List.map_map,Function.comp_def]

theorem conjugation (g : c.group) (j : Fin A.rank) :
    (A.orbitRow g j).toMul.val = (c.project g)⁻¹ * c.project (A.basisRep j).val * c.project g := by
  have eq := A.interval.act_val g (A.basis j)
  have hx := A.interval.lift_spec (A.basis j)
  rw [← hx] at eq
  exact eq

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (a : ∀ i, Abelian (z i)) (h : Visible a Γ)
include h

theorem moved_basis (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i)))
    (j : ∀ i, Fin (a i).rank) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => row (a i).chart.tests ((a i).orbitRow (g i) (j i))) := by
  let r := fun i => (g i)⁻¹ * ((a i).basisRep (j i)).val * g i
  have hn := h.degree
  have hr : Scan.Table Γ (fun i => (z i).group.subtype (r i)) :=
    ((hg.inv hn).mul (lifted a h j hj) hn).mul hg hn
  apply standard a h
  apply h.row r hr
  intro i
  rw [conjugation]
  change (z i).project ((g i)⁻¹ * _ * g i) = _
  rw [map_mul,map_mul,map_inv]

theorem matrix_word (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Word Γ (fun i => (a i).matrix (g i)) := by
  let l := fun i => List.finRange (a i).rank
  let k := fun i => (l i).length
  let j := fun w : Σ i, Fin (k i) => (l w.1).get w.2
  have hj : Num (Γ.bindFin k) (fun w => (j w).val) := by
    apply (Num.finIndex Γ k).congr
    intro w
    simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  exact Elimination.map_rows (p := fun i => (a i).interval.q)
    (V := fun i => (a i).interval.V) (cs := fun i => (a i).chart.tests)
    (l := l) (fun i => (a i).orbitRow (g i)) ((rank_num a h).congr (fun _ => List.length_finRange.symm))
    (moved_basis (fun w : Σ i, Fin (k i) => a w.1) (h.liftFin k)
      (fun w => g w.1) (hg.liftFin k) j hj)

end Abelian

end GI.LogSquared.QuotientChief
end
