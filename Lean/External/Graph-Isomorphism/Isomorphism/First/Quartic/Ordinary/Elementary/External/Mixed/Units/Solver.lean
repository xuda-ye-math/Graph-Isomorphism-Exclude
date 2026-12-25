module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Bridge

@[expose] public section

/-!
# The exact two-copy unit test

Run the projection comparison, preserve its failure marker and on
success return the lower left block in the original algebra basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.TwoCopies

theorem serves : Serves := by
  intro α Γ x h
  apply Nonunit.by_result (cs := fun i => (x i).cols)
    (fun i => (x i).comparison) h.comparison
  · intro β e miss
    apply (Word.bit _ false).congr
    intro j
    rw [Job.reply,Job.run_eq,miss]
    rfl
  · intro β e M hit hm
    have a := (h.reindex e).extract M hm
    apply ((Word.bit _ true).append a).congr
    intro j
    rw [Job.reply,Job.run_eq,hit]
    rfl


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
