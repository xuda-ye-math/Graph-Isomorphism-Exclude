module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtensionRead
public import Isomorphism.LogSquared.FrameRAM.PlaneExtensionMap
public import GIReduce.LogSquared.Positions.TreeDualImageSpaces

@[expose] public section

/-! # The scalar extension preserves the exact transporter and scales the work by its degree -/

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

variable {s : Session} (t : Ordinary s)

variable (e : t.d.Extension)
def extend : Ordinary s where
  d := e.space
  ρ := extendAction t.ρ e.E
  x := e.flat t.x
  y := e.flat t.y

theorem faithful_extension : (t.extend e).hit = t.hit := by
  ext g
  exact extend_spaces t.ρ e.E t.x.U t.y.U g

theorem scaled_work : (t.extend e).work = e.degree * t.work := by
  have h : (t.extend e).rank = t.rank := extended_rank e.E t.x.U
  rw [work,h,work]
  change t.rank * e.space.n = _
  rw [e.size,Nat.mul_left_comm]

theorem affordable (r : t.Live) (a : t.Central) :
    2 * (t.extend (t.extension r a)).work ≤ t.subtotal := by
  rw [t.scaled_work,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((t.relative_degree r a).trans
    (by rw [pow_two];exact Nat.le_mul_of_pos_left _ s.pos)))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
