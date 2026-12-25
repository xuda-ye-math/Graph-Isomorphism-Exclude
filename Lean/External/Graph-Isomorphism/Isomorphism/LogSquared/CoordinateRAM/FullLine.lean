module

public import Isomorphism.LogSquared.CoordinateRAM.PointFinishProducts
public import Isomorphism.LogSquared.CoordinateRAM.SignalAction
public import Isomorphism.LogSquared.CoordinateRAM.RowCombine
public import Isomorphism.LogSquared.CoordinateRAM.FullLineTape

@[expose] public section

/-! # All projective matches on an arbitrary pair of row vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option Elab.async false
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}

namespace LinePair

variable (y : ChiefJob) (i : Index y) (q : LinePair y i)

abbrev action := (family y).fixed (atRow y i)
abbrev small := Native.cut y.D y.covers y.main (atRow y i)

def localSolve (v z : rowSpace y i) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.linePart y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) v z

def answer :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.allLines y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

def part :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.linePiece y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

theorem merge : (answer y i q).answer =
    GI.GeneratorCoset.merge ((rowReps y i).map (part y i q)) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.line_merge y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

theorem exact_answer :
    GI.FiniteAlgebra.Transport.answers (answer y i q).answer = LineCorrection.lines (action y i) q.1 q.2 :=
  (answer y i q).correct

def bits := Solvable.reply (rowAct y i) (answer y i q).answer

theorem small_word :
    JobTape.lineWord y i q = Solvable.reply (branchAct y i) (localSolve y i q.1 q.2).answer := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.linePart_word y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q y.act

end LinePair

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
