module

public import Isomorphism.LogSquared.QuotientRAM.Basis

@[expose] public section

/-! # Basis lifts and coordinates of arbitrary elements -/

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

abbrev action : A.group →* Perm m := c.group.subtype.comp A.group.subtype
def lifts := (List.finRange A.rank).map A.basisRep
def valuesOf (g : A.group) := row A.chart.tests (A.vector g)

theorem values_formula (g : A.group) :
    A.valuesOf g = Codec.nat.list.put ((List.finRange A.rank).map
      fun j => (A.basis.coord j (A.vector g)).val) := by
  simp only [valuesOf,row,values,chart,Coordinates.fromBasis,List.map_map]
  rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (a : ∀ i, Abelian (z i)) (h : Visible a Γ)
include h

theorem coordinate (g : ∀ i, (a i).group)
    (hg : Scan.Table Γ (fun i => (a i).action (g i))) :
    Word Γ (fun i => (a i).valuesOf (g i)) :=
  standard a h (fun i => (a i).vector (g i))
    (h.row (fun i => (g i).val) hg (fun i => (a i).vector (g i)) (fun _ => rfl))

theorem basis_row (j : ∀ i, Fin (a i).rank) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => row (a i).interval.coordinates.tests ((a i).basis (j i))) := by
  let r := fun i => (List.finRange (a i).rank).map (a i).basis
  let k := fun i => (j i).cast (show (a i).rank = (r i).length by
    rw [show r i = _ from rfl,List.length_map,List.length_finRange])
  apply (Elimination.row_at h.width (basis_rows a h) (i := k) hj).congr
  intro i
  simp only [k,List.get_eq_getElem,List.getElem_map,List.getElem_finRange,Fin.val_cast]
  rfl

theorem lifted (j : ∀ i, Fin (a i).rank) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => (a i).action ((a i).basisRep (j i))) :=
  h.lift (fun i => (a i).basis (j i)) (basis_row a h j hj)

theorem list_visible : PermList Γ (fun i => (a i).lifts.map (a i).action) := by
  let l := fun i => List.finRange (a i).rank
  let k := fun i => (l i).length
  let j := fun w : Σ i, Fin (k i) => (l w.1).get w.2
  have hj : Num (Γ.bindFin k) (fun w => (j w).val) := by
    apply (Num.finIndex Γ k).congr
    intro w
    simp only [j,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have list := Atom.Probe.mapTables (l := l) (fun i j => (a i).action ((a i).basisRep j))
    ((rank_num a h).congr (fun _ => List.length_finRange.symm))
    (lifted (fun w : Σ i, Fin (k i) => a w.1) (h.liftFin k) j hj)
  apply Word.congr list
  intro i
  simp only [lifts,List.map_map]
  rfl

end Abelian

end GI.LogSquared.QuotientChief
end
