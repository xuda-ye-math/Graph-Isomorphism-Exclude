module

public import Isomorphism.LogSquared.CoordinateRAM.PointFinishProducts
public import Isomorphism.LogSquared.CoordinateRAM.PointSamplePackage
public import Isomorphism.LogSquared.CoordinateRAM.PointReduce

@[expose] public section

/-! # Observations for an arbitrary encoded pair in a fixed row -/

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

theorem local_word (hs : PermList Γ (fun b => cutRows (y b) (i b)))
    (obs : JobTape.ReadsObserved) :
    Word Γ (fun b => JobTape.lineWord (y b) (i b) (q b)) := by
  have v : SampleChart.Views Γ i q := by
    refine ⟨SampleChart.dimension h i hi,hl,hr,?_⟩
    intro β Δ e inc g hg
    exact SampleChart.actionMatrix (h.pull e inc) (fun z => i (e z)) (hi.weaken inc) g hg
  exact JobTape.BranchFacts.read (fun b => JobTape.facts (y b) (i b) (q b))
    h.data.degree hs (JobTape.boardTests y h l i hi hs) (obs y h l i hi hs q v)

omit l hl in
theorem backwards_word (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b))) :
    Word Γ (fun b => SampleChart.encode (y b) (i b)
      (SampleChart.move (y b) (i b) (g b)⁻¹ (q b).2)) := by
  have back : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b)⁻¹) :=
    Word.congr (hg.inv h.data.degree) fun b => congrArg (Codec.permutation _).put
      (map_inv (rowAct (y b) (i b)) (g b)).symm
  exact SampleChart.applyMove h i hi (fun b => (g b)⁻¹) back (fun b => (q b).2) hr

end LinePair

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
