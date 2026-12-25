module

public import Isomorphism.LogSquared.CoordinateRAM.FullLineShift

@[expose] public section

/-! # Measured row transport in the whole label stabilizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.FiniteAlgebra.Dispatch
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

namespace LinePair

variable {y : α → ChiefJob} (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (q : ∀ b, LinePair (y b) (i b))
    (hl : Word Γ (fun b => SampleChart.encode (y b) (i b) (q b).1))
    (hr : Word Γ (fun b => SampleChart.encode (y b) (i b) (q b).2))

include h l hi hl hr

theorem read (obs : JobTape.ReadsObserved) :
    Word Γ (fun b => bits (y b) (i b) (q b)) := by
  have both := rowScan h l i hi rowRestriction
  have gens : PermList Γ (fun b => cutRows (y b) (i b)) := both.2
  have result : Word Γ (fun b => Solvable.reply (rowAct (y b) (i b))
      (GI.GeneratorCoset.merge ((rowReps (y b) (i b)).map (part (y b) (i b) (q b))))) := by
    refine mergeDisplayed (G := fun b => ↥(stabilizerAt (y b) (i b)))
      (fun b => rowAct (y b) (i b)) (fun b => rowMergeRaw (y b) (i b))
      (fun b => rowReps (y b) (i b)) (fun b => part (y b) (i b) (q b))
      h.data.degree both.1 ?_
    intro β Δ e inc g hg
    exact shifted_word (h.pull e inc) (l.pull e inc) (fun b => i (e b))
      (hi.weaken inc) (fun b => q (e b)) (hl.weaken inc) (hr.weaken inc)
      (Word.weaken gens inc) obs g hg
  exact result.congr fun b => congrArg (Solvable.reply (rowAct (y b) (i b)))
    (merge (y b) (i b) (q b)).symm

end LinePair

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
