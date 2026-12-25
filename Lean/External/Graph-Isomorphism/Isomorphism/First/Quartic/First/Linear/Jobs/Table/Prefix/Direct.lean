module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Inputs
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Port

@[expose] public section

/-!
# Reducing the direct branch to the shared labelled-table loop

All numbered inputs to the local loop and its physical route are now
internal. This reduction preserves the adaptive script of the input
solver and the actual ordered generator list of its reply.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {r : Rates} {a : ℕ}

theorem direct (loop : Labelled.Solver) : DirectRuns r a := by
  intro α Γ z v h live
  let p := fun i => (z i).problem (h i)
  have port : Labelled.Live Γ p := v.port h live
  have inner := loop p (v.framed h) port
  have restore := Plays.finish inner
    (v := fun i => (z i).response ((z i).direct (h i)))
    (fun e ans => (v.reindex e).finish (fun i => h (e i)) ans)
  exact restore.congr (fun i => ((z i).direct_visible (h i)).symm) (fun _ => rfl)

theorem fromLabelled (loop : Labelled.Solver) (affine : AffineRuns r a)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a) :
    Computes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  tables affine (direct loop) aut

end GI.Quartic.TableRAM.Primitive

