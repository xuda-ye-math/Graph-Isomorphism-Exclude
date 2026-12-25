module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationDimensions
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationBand

@[expose] public section

/-! # The correction dimensions along the flag telescope -/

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

abbrev mass (j : ℕ) := 2 * finrank (ZMod s.p) (d.level j)
abbrev cost (j : ℕ) := 2 * finrank (ZMod s.p) (d.imageAt j)

theorem inc (j : ℕ) : d.cost j + d.mass j ≤ d.mass (j+1) := by
  have r := Cut.rank_split (d.level (j+1)) (d.level j)
  rw [inf_eq_right.mpr (d.nested j)] at r
  exact (show d.cost j + d.mass j = d.mass (j+1) by rw [cost,mass,mass,← mul_add,imageAt,r]).le

theorem bound : d.mass d.n ≤ 2*d.n :=
  Nat.mul_le_mul_left 2 ((d.level d.n).finrank_le.trans d.dimension.le)

theorem payAt (j : ℕ) (c : GeneratorCoset s.G) (hc : answers (some c) = (d.layer (j+1)).up.fibre) :
    2*((d.band j c).inside (d.band_contains j c hc)).n = d.cost j :=
  congrArg (2*·) (Slice.rank _ _ _)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
