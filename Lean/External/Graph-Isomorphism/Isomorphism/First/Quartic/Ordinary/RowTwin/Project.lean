module

public import Isomorphism.First.Quartic.Ordinary.RowMarked.Columns
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Basic

@[expose] public section

/-!
# Reading the two blocks of an expansion action

The top and the old points need not have equal degrees. The first
block is read without shifting. In the second block both the argument
and the image use the offset given by the top degree.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}

section

variable {G : α → Type} [∀ i, Group (G i)] {s n : α → ℕ}

private theorem back {y : ∀ i, Perm (n i)} {w : ∀ i, Perm (s i + n i)}
    (hs : Num Γ s) (hn : Num Γ n) (hw : Scan.Table Γ w)
    (hr : ∀ i j, w i (Fin.natAdd (s i) j) = Fin.natAdd (s i) (y i j)) : Scan.Table Γ y := by
  have index : Num (Γ.bindFin n) (fun b => (Fin.natAdd (s b.1) b.2).val) :=
    (hs.liftFin n).add (Num.finIndex Γ n)
  have h := (hw.liftFin n).apply (j := fun b => Fin.natAdd (s b.1) b.2) index
  apply Scan.table hn
  apply (h.sub (hs.liftFin n)).congr
  intro b
  simp only [hr,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem project (u : ∀ i, G i →* Perm (s i)) (v : ∀ i, G i →* Perm (n i))
    (l : ∀ i, List (G i)) (hs : Num Γ s) (hn : Num Γ n)
    (hw : PermList Γ (fun i => (l i).map (Linked.Input.MovingRows.pair (u i) (v i)))) :
    PermList Γ (fun i => (l i).map (u i)) ∧ PermList Γ (fun i => (l i).map (v i)) := by
  let w := fun i => Linked.Input.MovingRows.pair (u i) (v i)
  constructor
  · apply Atom.Pointwise.left_list l (fun i => u i) (fun i => w i) hs hn hw
    intro i g j
    rw [show w i g = _ from pairEq (u i) (v i) g,Factor.left]
  let count := fun i => (l i).length
  apply Atom.Probe.mapTables (l := l) (n := n) (fun i => v i)
    (Atom.Probe.count (l := l) (f := fun i => w i) hw)
  apply back (hs.liftFin count) (hn.liftFin count)
    (Atom.Probe.entries (l := l) (f := fun i => w i) hw (hs.add hn))
  intro b j
  dsimp only [w]
  rw [pairEq,Factor.right]

end

end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

