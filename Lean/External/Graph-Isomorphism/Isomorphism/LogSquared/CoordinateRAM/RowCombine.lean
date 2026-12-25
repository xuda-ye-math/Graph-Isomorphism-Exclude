module

public import Isomorphism.LogSquared.CoordinateRAM.RowFeed

@[expose] public section

/-! # Reduce the fixed row to the cut predicate and its restricted solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

theorem readFixed (test : ReadsCut) (read : ReadsBranch) : FixedVisible := by
  intro α Γ y h l q hl hr i hi
  have both := rowScan h l i hi test
  have gens : PermList Γ (fun b => cutRows (y b) (i b)) := both.2
  have result : Word Γ (fun b => Solvable.reply (rowAct (y b) (i b))
      (GI.GeneratorCoset.merge ((rowReps (y b) (i b)).map (rowPiece (y b) (i b) (q b))))) := by
    refine mergeDisplayed (G := fun b => ↥(stabilizerAt (y b) (i b)))
      (fun b => rowAct (y b) (i b)) (fun b => rowMergeRaw (y b) (i b))
      (fun b => rowReps (y b) (i b)) (fun b => rowPiece (y b) (i b) (q b))
      h.data.degree both.1 ?_
    intro β Δ e inc g hg
    exact rowShift (h.pull e inc) (l.pull e inc) (fun b => i (e b))
      (hi.weaken inc) (fun b => q (e b)) (hl.weaken inc) (hr.weaken inc)
      (Word.weaken gens inc) read g hg
  exact result.congr fun b => congrArg (Solvable.reply (rowAct (y b) (i b)))
    (fixedReply (y b) (i b) (q b)).symm

theorem render_rows (test : ReadsCut) (read : ReadsBranch) : Renders :=
  recover_fixed (readFixed test read)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
