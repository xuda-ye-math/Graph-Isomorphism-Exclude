module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryNarrow
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationService

@[expose] public section

/-! # The residual equation stays within the gap in the split charge -/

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
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)
variable (h : t.Stable u) (e : t.Fixed u)

theorem contains : (t.narrow u h e).Contains where
  values g := ⟨_,t.displacement u h e g,rfl⟩
  target := ⟨_,t.target_mem u e,rfl⟩

abbrev slim := (t.narrow u h e).inside (t.contains u h e)

theorem exact_slim : (t.slim u h e).fibre = t.hit :=
  ((t.narrow u h e).same (t.contains u h e)).trans (t.exact_point u h e)

theorem slim_bound : (t.slim u h e).n ≤ t.gap u := by
  rw [slim,Equation.Slice.rank]
  exact (Gap.size t.d t.x.U u.U).trans (Gap.dimensions t.d t.x.U u.U).le

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
