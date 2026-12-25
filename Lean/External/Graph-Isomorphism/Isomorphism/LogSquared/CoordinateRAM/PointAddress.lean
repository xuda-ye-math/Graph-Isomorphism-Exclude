module

public import Isomorphism.LogSquared.CoordinateRAM.PointCells

@[expose] public section

/-! # Enumerate both indices using only the position count and local lengths -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

structure Located (Γ : Formula.Context α) (x : α → PointBoard)
    (c : ∀ i, (x i).Cell) : Prop where
  site : Num Γ (fun i => (c i).1.val)
  row : Num Γ (fun i => (c i).2.val)

structure Lengths (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  count : Num Γ (fun i => (x i).positions.length)
  spans : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k : ∀ i, (x (e i)).Site, Num Δ (fun i => (k i).val) →
      Num Δ (fun i => (x (e i)).span (k i))

theorem band_visible (k : ∀ i, (x i).Site) (hk : Num Γ (fun i => (k i).val))
    (hs : Num Γ (fun i => (x i).span (k i))) :
    Archive.Visible Γ (fun i => (x i).address) (fun i => (x i).band (k i)) := by
  let l := fun i => List.finRange ((x i).span (k i))
  let n := fun i => (l i).length
  apply Archive.map (f := fun i => (x i).address) l (fun i j => ⟨k i,j⟩)
    (hs.congr fun _ => List.length_finRange.symm)
  apply ((hk.liftFin n).put.append ((Num.finIndex Γ n).put.append (Word.const _ []))).congr
  intro z
  simp only [address,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]

namespace Lengths
variable (h : Lengths Γ x)
include h

theorem cells : Archive.Visible Γ (fun i => (x i).address) (fun i => (x i).cells) := by
  let l := fun i => List.finRange (x i).positions.length
  let n := fun i => (l i).length
  let k := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have hk : Num (Γ.bindFin n) (fun z => (k z).val) :=
    (Num.finIndex Γ n).congr fun z => by simp only [k,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  refine @Archive.flatMap α Γ (fun i => (x i).Site) (fun i => (x i).Cell)
    (fun i => (x i).address) l (fun i => (x i).band)
    (h.count.congr fun _ => List.length_finRange.symm) ?_
  exact band_visible (Γ := Γ.bindFin n) (x := fun z => x z.1) k hk
    (h.spans (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ k hk)

theorem total : Num Γ (fun i => (x i).points.length) :=
  h.cells.count.congr fun i => (List.length_map _).symm.trans (congrArg List.length (x i).cells_eq)

theorem locate (j : ∀ i, Fin (x i).points.length) (hj : Num Γ (fun i => (j i).val)) :
    Located Γ x (fun i => (x i).atIndex (j i)) := by
  have a : Word Γ (fun i => (x i).address ((x i).atIndex (j i))) :=
    h.cells.get (fun i => Fin.cast ((List.length_map _).symm.trans
      (congrArg List.length (x i).cells_eq)).symm (j i)) hj
  refine ⟨a.headField.congr fun _ => field_zero _ _,?_⟩
  apply (a.field (Num.const _ 1)).congr
  intro i
  rw [address,show 1 = 0+1 from rfl,field_succ,field_zero]

end Lengths
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
