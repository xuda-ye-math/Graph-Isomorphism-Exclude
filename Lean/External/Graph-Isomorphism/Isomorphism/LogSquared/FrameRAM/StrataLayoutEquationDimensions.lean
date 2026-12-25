module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationInside
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationHeight

@[expose] public section

/-! # Prime dimensions of subspaces and quotients are complementary -/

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
variable {s : Session} (d : Equation s) (u : Slice d)
attribute [local instance] finite

theorem Slice.rank (c : u.Contains) : (u.inside c).n = finrank (ZMod s.p) u.U :=
  ((u.inside c).dimension).symm

theorem Slice.dim_add : u.up.n + finrank (ZMod s.p) u.U = d.n := by
  rw [← u.up.dimension,← d.dimension]
  exact u.U.finrank_quotient_add_finrank

theorem Slice.less : u.up.n ≤ d.n :=
  (Nat.le_add_right _ _).trans (u.dim_add d).le

theorem zero (e : d.n = 0) : d.fibre = Set.univ := by
  have z := d.dimension.trans e
  have : Subsingleton d.V := Module.finrank_zero_iff.mp z
  exact Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
