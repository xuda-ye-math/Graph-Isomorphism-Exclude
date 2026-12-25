module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Return
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Solver

@[expose] public section

/-!
# Physical mixed restoration over the prime field

The machine computes the selected subgroup, every linear request,
and the full ordered reply, starting from the visible node and the
relaxed generator coset.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

theorem restored (h : Prime.Visible Γ x) : Local.Restore Γ (fun i => (x i).a) :=
  restore LinearRAM.serves h

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

