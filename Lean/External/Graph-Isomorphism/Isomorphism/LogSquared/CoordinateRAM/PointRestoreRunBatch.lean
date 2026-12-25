module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreBatch
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreEach

@[expose] public section

/-! # Read only the requested generator matrices in a solvable job -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.RAM.Quartic GI.RAM.ShortRead

theorem runBatch (q : α → LinearRAM.Job)
    (hm : Num Γ (fun i => (q i).n))
    (hl : PermList Γ (fun i => (q i).N.gens.map (q i).act))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (a : β → α), Inclusion Γ Δ a →
      ∀ k : ∀ i, (q (a i)).N.G, Scan.Table Δ (fun i => (q (a i)).act (k i)) →
        Word Δ (fun i => (q (a i)).rows ((q (a i)).images (k i)))) :
    Word Γ (fun i => (q i).matrices) :=
  batch (q := q) (Atom.Probe.count (l := fun i => (q i).N.gens)
      (f := fun i => ⇑(q i).act) hl)
    (feed (fun i => ⇑(q i).act) (fun i => (q i).N.gens)
      (fun i g => (q i).rows ((q i).images g)) hm hl
      (fun a inc k _ => one a inc k))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
