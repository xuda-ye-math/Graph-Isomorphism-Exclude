module

public import GIMachine.First.Direct.Coordinate.Wire
public import GIMachine.First.Direct.Extension.Columns

@[expose] public section

/-!
# Labelling the ordered extension generators

The paired views are read at the identical list index. Each projection
gets its own point action. Their disjoint union is the requested label
permutation, with the first faithful permutation retained as a key.
-/

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}

theorem columns (h : Given Γ u) (z : ∀ i, Column (u i))
    (ext : Scan.Batch Γ (fun i => (u i).extension.gens.map
      (fun g => ((u i).base.action g.val.1.val,(u i).base.action g.val.2.val))))
    (hn : Num Γ (fun i => (z i).n)) (run : Action Γ u (fun i => (z i).points)) :
    Scan.Batch Γ (fun i => pairs (u i) (z i).labels) := by
  let l := fun i => (u i).extension.gens
  let k := fun i => (l i).length
  let left := fun i (g : (u i).pairs) => (u i).base.action g.val.1.val
  let right := fun i (g : (u i).pairs) => (u i).base.action g.val.2.val
  have a : Image.PermList Γ (fun i => (l i).map (left i)) := by
    apply Word.congr (Extension.left h.size h.size ext)
    intro i
    simp only [List.map_map,Function.comp_def]
    rfl
  have b : Image.PermList Γ (fun i => (l i).map (right i)) := by
    apply Word.congr (Extension.right h.size h.size ext)
    intro i
    simp only [List.map_map,Function.comp_def]
    rfl
  let g := fun t : Σ i, Fin (k i) => (l t.1).get t.2
  have h₁ := run k (fun t => (g t).val.1) (Atom.Probe.entries (l := l) (f := left) a h.size)
  have h₂ := run k (fun t => (g t).val.2) (Atom.Probe.entries (l := l) (f := right) b h.size)
  have hk := Atom.Probe.count (l := l) (f := left) a
  have localAction := both (Γ := Γ.bindFin k) (fun t => z t.1) (hn.liftFin k) g h₁ h₂
  let images := fun i => (z i).labels.points.toPerm
  have all := Atom.Probe.mapTables (l := l) (fun i => images i) hk localAction
  exact Extension.paired l left (fun i => images i) h.size ((Num.const Γ 2).mul hn) a all

end GI.RAM.First.Direct.Coordinate
