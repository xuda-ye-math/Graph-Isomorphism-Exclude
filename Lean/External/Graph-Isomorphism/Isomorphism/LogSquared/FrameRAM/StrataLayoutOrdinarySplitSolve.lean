module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySplit
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryScalar
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryPass
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCheck

@[expose] public section

/-! # The final sweep after the kernel operators split -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}

variable (r : Read Γ d)
include r

theorem Read.by_scalar (h : ∀ i, (d i).Scalar) :
    Session.Bill Γ s (fun i => (d i).work) (fun i => (d i).hit) := by
  apply r.check
  intro β Δ e inc live
  exact (r.pull inc).scalar live (fun i => h (e i))

theorem Read.by_splitting (aff : Residual) (h : ∀ i, (d i).Splitting) :
    Session.Bill Γ s (fun i => 2 * (d i).work) (fun i => (d i).hit) := by
  apply r.pass aff (fun _ => 2) _ (fun _ => le_rfl)
  intro β Δ e _ j c a
  exact (a.by_scalar (fun i => ((d (e i)).factor (j i)).scalar_after (c i)
    ((d (e i)).factor_scalar (j i) (h (e i))))).widen
      (fun _ => Nat.le_mul_of_pos_left _ (by decide))

abbrev Reduced {v : Session} (t : Ordinary v) := scalarOn v.δ t.ρ

def ReducedCases : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {v : β → Session} {a : ∀ i, Ordinary (v i)},
    Read Δ a → (∀ i, (a i).Reduced) → Session.Bill Δ v (fun i => (a i).price)
      (fun i => (a i).hit)

omit r in
theorem price_after {v : Session} (t : Ordinary v) (c : GeneratorCoset v.G) :
    (t.after c).price = 2 * v.M^3 * t.work := rfl

theorem Read.by_reduced (aff : Residual) (go : ReducedCases) :
    Session.Bill Γ s (fun i => (d i).price) (fun i => (d i).hit) := by
  refine r.pass aff (fun i => 2 * (s i).M^3) ?_
    (fun i => Nat.le_mul_of_pos_right _ (pow_pos (s i).pos _))
  intro β Δ e _ j c a
  have z := go (v := fun i => (s (e i)).tail (c i))
    (a := fun i => ((d (e i)).factor (j i)).after (c i)) a
    (fun i => (d (e i)).reduced (j i) (c i))
  exact z.widen (fun i => (price_after ((d (e i)).factor (j i)) (c i)).le)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
