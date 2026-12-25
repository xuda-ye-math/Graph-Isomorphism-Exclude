module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySplitField
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtendRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCentralPass
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationComplete

@[expose] public section

/-! # Ordinary transport under the full image-layer hypotheses -/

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
namespace Ordinary

theorem centralCases : CentralCases := by
  intro α Γ s d u h
  apply u.check
  intro β Δ e inc r
  let a := fun i => h (e i)
  have z := u.pull inc
  have he := z.extension r a
  have k := (z.extend he).by_splitting (residual Equation.complete)
    (fun i => (d (e i)).split_field (r i) (a i))
  exact (k.widen (fun i => (d (e i)).affordable (r i) (a i))).change
    (fun i => (d (e i)).faithful_extension _)

theorem complete : Positive := positive Equation.centralCases centralCases

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
