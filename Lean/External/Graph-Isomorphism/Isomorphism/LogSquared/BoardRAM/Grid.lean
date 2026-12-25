module

public import Isomorphism.LogSquared.BoardRAM.Directory

@[expose] public section

/-! # Flatten variable length rows in their prescribed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

structure Grid where
  I : Type
  rows : List I
  F : I → Type
  entries : ∀ i, List (F i)

namespace Grid
variable (g : Grid)
abbrev size := g.rows.length
abbrev count (j : Fin g.size) := (g.entries (g.rows.get j)).length
abbrev all := g.rows.sigma g.entries
abbrev point (j : Fin g.size) (k : Fin (g.count j)) : Sigma g.F :=
  ⟨g.rows.get j, (g.entries (g.rows.get j)).get k⟩

theorem length_eq : g.all.length = ∑ j, g.count j := by
  suffices ∀ (l : List g.I), (l.sigma g.entries).length =
      ∑ j : Fin l.length, (g.entries (l.get j)).length from this g.rows
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sigma_cons,List.length_append,List.length_map,ih]
    exact (Fin.sum_univ_succ (fun j : Fin (l.length+1) =>
      (g.entries ((x :: l).get j)).length)).symm

theorem column_eq (f : Sigma g.F → ℕ) :
    column g.all f = (List.finRange g.size).flatMap (fun j =>
      (List.finRange (g.count j)).flatMap (fun k => Codec.nat.put (f (g.point j k)))) := by
  have aux {X : Type} (l : List X) (a : X → Bits) :
      (List.finRange l.length).flatMap (fun j => a (l.get j)) = l.flatMap a := by
    rw [← List.flatMap_map,← List.ofFn_eq_map,List.ofFn_get]
  simp only [RowMarks.column,all,fields,List.sigma,List.flatMap_map,List.flatMap_assoc]
  unfold point count size
  rw [← aux g.rows (fun i => (g.entries i).flatMap (fun x => Codec.nat.put (f ⟨i,x⟩)))]
  congr 1
  funext j
  exact (aux (g.entries (g.rows.get j)) (fun x => Codec.nat.put (f ⟨g.rows.get j,x⟩))).symm

structure Shown (Γ : Formula.Context α) (g : α → Grid) : Prop where
  size : Num Γ (fun i => (g i).size)
  count : Num (Γ.bindFin fun i => (g i).size) (fun z => (g z.1).count z.2)

namespace Shown
variable {g : α → Grid} (h : Shown Γ g)
include h

theorem length : Num Γ (fun i => (g i).all.length) :=
  (Num.sumFin h.size (f := fun i j => (g i).count j) h.count).congr (fun i => (g i).length_eq.symm)

theorem extract (f : ∀ i, Sigma (g i).F → ℕ)
    (hf : Num ((Γ.bindFin fun i => (g i).size).bindFin fun z => (g z.1).count z.2)
      (fun z => f z.1.1 ((g z.1.1).point z.1.2 z.2))) :
    Word Γ (fun i => column (g i).all (f i)) :=
  (tabulate h.size (fun i j => (List.finRange ((g i).count j)).flatMap fun k =>
    Codec.nat.put (f i ((g i).point j k))) (tabulate h.count (fun z k =>
      Codec.nat.put (f z.1 ((g z.1).point z.2 k))) hf.put)).congr
        (fun i => ((g i).column_eq (f i)).symm)

end Shown
end Grid

end GI.LogSquared.Wide.Wire.ShortBoards
end
