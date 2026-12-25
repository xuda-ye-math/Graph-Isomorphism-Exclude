module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutVectorCase

@[expose] public section

/-! # Use the faithful session label for the exact scalar correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
open GI.LogSquared.Coordinates GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Correction
namespace VectorCase
variable {s : Session} (v : VectorCase s)
    (z : Option (GeneratorCoset s.G)) (hz : answers z = v.lines)

def task : Affine.Correction.Task where
  p := s.p
  P := Fin s.a.degree
  H := s.G
  Y := (Pullback.numbered s.old s.faithful).D
  m := s.a.degree
  act := s.old
  number := Equiv.refl _
  order := (Pullback.numbered s.old s.faithful).order
  numbered := Pullback.numbered_act s.old s.faithful
  F := v.d.F
  k := v.d.e
  B := v.d.b
  V := v.d.V
  n := v.d.width
  e := v.d.basis
  ρ := v.ρ
  left := v.x
  right := v.y
  reply := z
  valid := hz

theorem exact_reply : answers (v.task z hz).answer = v.exactSet :=
  (LineCorrection.restore v.ρ v.d.basis (Pullback.numbered s.old s.faithful).D
    v.d.b v.x v.y z hz).correct
end VectorCase
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
