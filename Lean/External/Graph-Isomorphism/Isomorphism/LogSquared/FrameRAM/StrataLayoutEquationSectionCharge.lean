module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationSection

@[expose] public section

/-! # The prime dimensions telescope after restriction -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup GI.LogSquared.Wide.Wire GI.RadicalFree
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open Blocks.Sections Double.Base GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Equation
variable {s : Session} (d : Equation s)
attribute [local instance] finite

abbrev valueAt (j : ℕ) := 2 * finrank (ZMod s.p) (d.spanAt j)
abbrev debitAt (j : ℕ) := 2 * finrank (ZMod s.p) (d.part j)

theorem increase (j : ℕ) : d.debitAt j + d.valueAt j ≤ d.valueAt (j+1) := by
  have r := Cut.rank_split (d.spanAt (j+1)) (d.spanAt j)
  rw [inf_eq_right.mpr (d.le_next j)] at r
  exact (show d.debitAt j + d.valueAt j = d.valueAt (j+1) by rw [debitAt,valueAt,valueAt,← mul_add,part,r]).le

theorem totalCost : d.valueAt d.n ≤ 2*d.n :=
  Nat.mul_le_mul_left 2 ((d.spanAt d.n).finrank_le.trans d.dimension.le)

theorem ticket (j : ℕ) (c : GeneratorCoset s.G) (hc : answers (some c) = (d.chief (j+1)).up.fibre) :
    2*((d.quotientPart j c).inside (d.quotient_contains j c hc)).n = d.debitAt j :=
  congrArg (2*·) (Slice.rank _ _ _)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
