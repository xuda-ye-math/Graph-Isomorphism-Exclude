module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryQuotient

@[expose] public section

/-! # Successive top comparisons have identical transporters -/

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

theorem consecutive : (t.stage (j+1)).hit = (t.stage j).topSet (t.face j) := by
  rw [stage,t.high]
  ext g
  change t.cover.move (t.x.U ⊔ (t.component (j+1)).U) g = _ ↔
    (t.cover.quotient (t.retained j)).move
      (t.x.U.map (t.component j).U.mkQ ⊔ (t.component (j+1)).U.map (t.component j).U.mkQ) g =
    t.y.U.map (t.component j).U.mkQ ⊔ (t.component (j+1)).U.map (t.component j).U.mkQ
  rw [(t.cover.quotient (t.retained j)).move_sup,t.cover.quotient_move,t.cover.quotient_move,
    t.cover.move_sup,t.retained (j+1) g,higher (t.upward j)]

theorem start_all : (t.stage t.d.n).hit = Set.univ := by
  rw [stage,t.high]
  apply Set.eq_univ_of_forall
  intro g
  change t.cover.move (t.x.U ⊔ (t.component t.d.n).U) g = t.y.U ⊔ (t.component t.d.n).U
  rw [t.exhausted,sup_top_eq,sup_top_eq,t.cover.move_top]

theorem end_hit : (t.stage 0).hit = t.hit := by
  rw [stage,t.high]
  unfold topSet
  rw [t.empty,sup_bot_eq,sup_bot_eq]
  rfl

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
