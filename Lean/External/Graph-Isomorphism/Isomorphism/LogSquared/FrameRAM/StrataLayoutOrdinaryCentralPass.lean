module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCenter
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryResidual
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationReduce

@[expose] public section

/-! # Reduce both sweeps to the two central operator problems -/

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

def CentralCases : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {v : β → Session} {a : ∀ i, Ordinary (v i)},
    Read Δ a → (∀ i, (a i).Central) → Session.Bill Δ v (fun i => (a i).subtotal)
      (fun i => (a i).hit)

theorem commutingCases (aff : Residual) (go : CentralCases) : CommutingCases := by
  intro α Γ s d r h
  refine r.pass aff (fun i => 2 * (s i).M^2) ?_
    (fun i => Nat.le_mul_of_pos_right _ (pow_pos (s i).pos _))
  intro β Δ e _ j c a
  have z := go (v := fun i => (s (e i)).tail (c i))
    (a := fun i => ((d (e i)).factor (j i)).after (c i)) a
    (fun i => ((d (e i)).factor (j i)).central_after
      (((d (e i)).factor (j i)).central ((d (e i)).commute_factor (h (e i)) (j i))
        ((d (e i)).simple (j i))) (c i))
  exact z.widen (fun _ => le_rfl)

theorem positive (eq : Equation.CentralCases) (go : CentralCases) : Positive := by
  intro β Δ s d r _
  have aff : Residual := residual (Equation.service eq)
  exact r.by_reduced aff (reducedCases (commutingCases aff go))

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
