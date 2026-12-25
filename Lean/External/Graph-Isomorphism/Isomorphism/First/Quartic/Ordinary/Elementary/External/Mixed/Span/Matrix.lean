module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Action
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Displayed matrices and ordered lists of their rows
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable {l : ∀ i, List (x i).N.V}

theorem rows (h : Archive.Visible Γ (fun i => (x i).row) l) :
    Word Γ (fun i => (x i).rows (l i)) := by
  have w := Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (x i).r.tests) (l := l) (fun _ => id) h.count h.entries
  simpa only [List.map_id] using w

theorem entries (h : Prime.Seen Γ x) (hl : Word Γ (fun i => (x i).rows (l i))) :
    Archive.Visible Γ (fun i => (x i).row) l :=
  Archive.visible (Elimination.count (cs := fun i => (x i).r.tests) (xs := l) hl)
    (Elimination.all_rows (cs := fun i => (x i).r.tests) (xs := l) (RestoreRAM.width h) hl)

theorem echelon (h : Prime.Seen Γ x) (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows (FiniteAlgebra.basisRows (x i).b (l i))) :=
  Elimination.echelon (fun i => (x i).r.tests) l h.prime (RestoreRAM.width h) hl

theorem acted (h : Prime.Seen Γ x) (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (hl : Word Γ (fun i => (x i).rows (l i))) :
    Word Γ (fun i => (x i).rows ((l i).map ((x i).N.D.action.act (g i)))) := by
  have m := entries (x := x) (l := l) h hl
  let s := fun i => (l i).length
  exact rows (x := x) (Archive.map l (fun i => (x i).N.D.action.act (g i)) m.count
    (RestoreRAM.actionAt (h.liftFin s) (fun z => g z.1) (hg.liftFin s)
      (fun z => (l z.1).get z.2) m.entries))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

