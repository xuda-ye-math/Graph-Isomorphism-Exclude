module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryQuotient

@[expose] public section

/-! # A telescoping potential for the projective comparison -/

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
variable {s : Session} (t : Ordinary s) (j : ℕ)

theorem same_work :
    ((t.stage j).above (t.face j) (t.fixed_face j)).work = (t.stage (j+1)).work := by
  rw [((t.stage j).above (t.face j) (t.fixed_face j)).charge,(t.stage (j+1)).charge]
  change t.d.e * (finrank t.d.F ((t.x.U.map (t.component j).U.mkQ).map
      (((t.component (j+1)).U.map (t.component j).U.mkQ).mkQ)) *
      finrank t.d.F ((t.d.V ⧸ (t.component j).U) ⧸ ((t.component (j+1)).U.map (t.component j).U.mkQ))) =
    t.d.e * (finrank t.d.F (t.x.U.map (t.component (j+1)).U.mkQ) *
      finrank t.d.F (t.d.V ⧸ (t.component (j+1)).U))
  exact congrArg (t.d.e * ·) (congrArg₂ Nat.mul (double_rank (X := t.x.U) (t.upward j))
    (double_dim (t.upward j)))

theorem expense :
    (t.stage (j+1)).work + (t.factor j).work + t.slack j ≤ (t.stage j).work :=
  t.same_work j ▸ (t.stage j).cut_price (t.face j) (t.fixed_face j)

theorem stage_work_le : (t.stage j).work ≤ t.work :=
  (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
    (t.cut_price (t.component j) (t.retained j)))

variable (k : ℕ)
def potential := k * t.work - k * (t.stage j).work
def cost := k * (t.factor j).work + 2 * t.slack j

theorem increase (hk : 2 ≤ k) : t.cost j k + t.potential j k ≤ t.potential (j+1) k := by
  have a := Nat.mul_le_mul_left k (t.expense j)
  rw [Nat.mul_add,Nat.mul_add] at a
  have b := Nat.mul_le_mul_right (t.slack j) hk
  have c := Nat.mul_le_mul_left k (t.stage_work_le j)
  unfold cost potential
  omega

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
