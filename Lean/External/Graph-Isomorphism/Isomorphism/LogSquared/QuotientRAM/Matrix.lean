module

public import Isomorphism.LogSquared.QuotientRAM.Column

@[expose] public section

/-! # Paired generators including the two independent denominators -/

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

open GI.RAM.First.Affine.Chart.Seed
namespace Piece
variable {c} (P : Piece c)

def leftLow : List (Perm (m+m)) :=
  P.job.relations.map fun g => P.pairAct (g,1)

def rightLow : List (Perm (m+m)) :=
  P.job.relations.map fun g => P.pairAct (1,g)

def matrix (j : P.Index) :=
  ((List.finRange P.representatives.length).flatMap (P.column j) ++ P.rightLow) ++
    (P.rightLow ++ P.leftLow)

theorem matrix_eq (j : P.Index) :
    (P.job.seed.copies.swapped j).map P.pairAct = P.matrix j := by
  let a : P.job.U × P.job.U → Perm (m+m) := P.pairAct
  change (P.job.seed.copies.swapped j).map a = _
  simp only [GI.Tables.Fixed.Copies.swapped,GI.Tables.Fixed.Copies.both,
    GI.Tables.Fixed.Copies.pairs,productGenerators,List.map_map,List.map_append,
    List.map_flatMap]
  rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i)) (h : Given p Γ)

include h

theorem denominator :
    PermList Γ (fun i => (p i).leftLow) ∧ PermList Γ (fun i => (p i).rightLow) := by
  let v := fun i => (p i).chart
  let l := fun i => (p i).job.relations
  have low := relations (fun i => (p i).job) (base h.cover)
  have hl := chartList p l low
  have count := Atom.Probe.count (l := l) (f := fun i => (v i).act) hl
  have one := Pairing.units v l h.cover.degree count
  exact ⟨Pairing.join v v l (fun _ g => g) (fun _ _ => 1) h.cover.degree h.cover.degree hl one,
    Pairing.join v v l (fun _ _ => 1) (fun _ g => g) h.cover.degree h.cover.degree one hl⟩

theorem matrix_list (j : ∀ i, (p i).Index) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => (p i).matrix (j i)) := by
  let rows := fun i => List.finRange (p i).representatives.length
  let k := fun i => (rows i).length
  have hk : Num Γ k := (bound p h).congr (fun _ => List.length_finRange.symm)
  let r := fun w : Σ i, Fin (k i) => (rows w.1).get w.2
  have hr : Num (Γ.bindFin k) (fun w => (r w).val) := by
    apply (Num.finIndex Γ k).congr
    intro w
    simp only [r,rows,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have cols := column_list (fun w : Σ i, Fin (k i) => p w.1) (liftFin p h k) (fun w => j w.1) r
    (hj.liftFin k) hr
  have full := Atom.Probe.collect (l := rows) (fun i => (p i).column (j i)) hk cols
  obtain ⟨left,right⟩ := denominator p h
  exact PermList.append (PermList.append full right) (PermList.append right left)

end Piece

end GI.LogSquared.QuotientChief
end
