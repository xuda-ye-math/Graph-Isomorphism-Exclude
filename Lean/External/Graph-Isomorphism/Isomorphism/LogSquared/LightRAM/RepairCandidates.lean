module

public import Isomorphism.LogSquared.LightRAM.RepairVisible
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Enumerate

@[expose] public section

/-!
# Exact sublist order for the small-support kernel

The bounded subset scan uses the first slot as the most significant
bit. The kernel uses `List.sublists`, which uses that slot as the least
significant bit. Reverse the slot order for the scan, then reverse each
mask to read it in the original numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

open GI.Tables GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open RestoreRAM (reversed candidates_eq reverse_mask)

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data aux Γ t)
include h

theorem candidates :
    Roster Γ (fun i => board (t i).x.x)
      (fun i => Batches.candidates (t i).xs (t i).x.B.t) := by
  let A := fun i => board (t i).x.x
  let l := fun i => Batches.candidates (t i).xs (t i).x.B.t
  have d := h.visible.display
  have c := Cover.choices (A := fun i => reversed (A i)) d.count d.power d.parameter
  have cc : Roster Γ (fun i => reversed (A i)) l :=
    Archive.Visible.congr c fun i => (candidates_eq (t i).xs (A i).d.distinct _).symm
  apply Archive.visible (X := fun i => Finset (A i).X) (f := fun i => (A i).code) (l := l)
    (Archive.Visible.count cc)
  exact (Archive.Visible.entries cc).reverse.congr fun z => reverse_mask (A z.1) _

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
