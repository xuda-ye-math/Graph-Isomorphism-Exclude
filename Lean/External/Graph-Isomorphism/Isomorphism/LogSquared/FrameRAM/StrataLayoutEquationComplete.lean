module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPrincipalRead
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationReduce

@[expose] public section

/-! # Affine transport with the full correction coset at twice the prime dimension -/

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
variable {α : Type} {Γ : Formula.Context α} {s : α → Session} {d : ∀ i, Equation (s i)}

theorem Read.nonsilent (h : Read Γ d)
    (a : ∀ i, (d i).Central) (live : ∀ i, ¬(d i).silent) :
    Session.Bill Γ s (fun i => 2 * (d i).n) (fun i => (d i).fibre) := by
  obtain ⟨l,e,w⟩ := h.periods a
  obtain ⟨v,hv,b⟩ := h.shift a live
  have r := h.transport a live l e w v hv
  have q := r.exact (fun i => (d i).transport_scalar (a i) (live i) (l i) (e i) (v i))
  refine h.restore a l e ?_
  exact (q.change (fun i => (d i).transport_iff (a i) (live i) (l i) (e i) (v i) (b i))).widen
    (fun i => ((d i).transport_size (a i) (live i) (l i) (e i) (v i)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))

theorem centralCases : CentralCases := by
  intro β Δ v x h a
  apply Session.Bill.split h.silentBit
  · let e := @Subtype.val β (fun i => (x i).silent)
    have inc : Inclusion Δ (Δ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact (h.pull inc).silentAnswer (fun i => i.property)
  let e := @Subtype.val β (fun i => ¬(x i).silent)
  have inc : Inclusion Δ (Δ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact (h.pull inc).nonsilent (fun i => a (e i)) (fun i => i.property)

theorem complete : Service := service centralCases
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
