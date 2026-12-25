module

public import Isomorphism.LogSquared.CoordinateRAM.FullLine
public import Isomorphism.LogSquared.CoordinateRAM.FullLineRead
public import Isomorphism.LogSquared.CoordinateRAM.FullLineTranslate

@[expose] public section

/-! # Lifting each restricted line coset without choosing a scalar -/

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

open GI.Tables GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace LinePair

theorem shift (y : ChiefJob) (i : Index y) (q : LinePair y i) (g : stabilizerAt y i) :
    Adjusted.shift false y.s ((Codec.permutation y.s).put (rowAct y i g))
      (JobTape.lineWord y i (q.1,SampleChart.move y i g⁻¹ q.2)) =
        Solvable.reply (rowAct y i) (part y i q g) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.line_shift y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q y.act g

variable {y : α → ChiefJob} (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (q : ∀ b, LinePair (y b) (i b))
    (hl : Word Γ (fun b => SampleChart.encode (y b) (i b) (q b).1))
    (hr : Word Γ (fun b => SampleChart.encode (y b) (i b) (q b).2))

include h l hi hl hr

theorem shifted_word (hs : PermList Γ (fun b => cutRows (y b) (i b)))
    (obs : JobTape.ReadsObserved) (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b))) :
    Word Γ (fun b => Solvable.reply (rowAct (y b) (i b))
      (part (y b) (i b) (q b) (g b))) := by
  let t : ∀ b, LinePair (y b) (i b) := fun b =>
    ((q b).1,SampleChart.move (y b) (i b) (g b)⁻¹ (q b).2)
  have hw := local_word h l i hi t hl (backwards_word h i hi q hr g hg) hs obs
  exact (Adjusted.shift_word false h.data.degree hg hw).congr fun b =>
    shift (y b) (i b) (q b) (g b)

end LinePair

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
