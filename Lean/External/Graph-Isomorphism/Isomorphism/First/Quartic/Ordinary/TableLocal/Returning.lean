module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Backward
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reply

@[expose] public section

/-!
# Reading a split answer in the original wreath action

The outer permutation is shared between the two actions. On each
destination block the two parts are converted by the paired lift,
with the original order of the product generators.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

section One

variable {d s : ℕ} {G : Type} [Group G] {R : Numbered d s G} (S : Split R) (w : Tables.Question d G)

abbrev initialGroup (R : Numbered d s G) (w : Tables.Question d G) :=
  w.problem.group (oldBase R w)

abbrev liftedGroup := (S.rebase w).problem.group (newBase S w)

end One

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem projectedShape : ShortRead.Shape Γ (fun i => (S i).request (w i)) :=
  ⟨h.blocks,h.topSize,h.localSize.add h.auxiliary⟩

theorem oldDegree : Num Γ (fun i => (w i).problem.q +
    (w i).problem.q * (s i + (w i).extra.degree)) :=
  h.blocks.add (h.blocks.mul h.oldSize)

theorem newDegree : Num Γ (fun i => (w i).problem.q +
    (w i).problem.q * ((S i).b + ((S i).t + (w i).extra.degree))) :=
  h.blocks.add (h.blocks.mul h.newSize)

theorem read (z : ∀ i, ((S i).rebase (w i)).problem.Source)
    (hz : Scan.Table Γ (fun i => (liftedGroup (S i) (w i)).action (z i))) :
    Scan.Table Γ (fun i => (initialGroup (R i) (w i)).action
      ((S i).read (w i) (z i))) := by
  have a := TableRAM.rows (q := fun i => (w i).problem.q)
    (fun i => newBase (S i) (w i)) z h.newSize h.blocks hz
  apply ShortRead.row_table (fun i => oldBase (R i) (w i))
    (fun i => (S i).read (w i) (z i)) h.oldSize h.blocks
  exact ⟨a.outer,(h.liftFin (fun i => (w i).problem.q)).back
    (fun t => (z t.1).base t.2) a.base⟩

theorem readList (l : ∀ i, List ((S i).rebase (w i)).problem.Source)
    (hl : PermList Γ (fun i => (l i).map (liftedGroup (S i) (w i)).action)) :
    PermList Γ (fun i => ((l i).map ((S i).read (w i))).map
      (initialGroup (R i) (w i)).action) := by
  apply TableRAM.projectList l (fun i => (liftedGroup (S i) (w i)).action)
    (fun i => (initialGroup (R i) (w i)).action) (fun i => (S i).read (w i)) h.newDegree hl
  exact fun z hz => (h.liftFin (fun i => (l i).length)).read z hz

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal

