module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryOperator
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryMatrices
public import Isomorphism.SingleExponential.Auxiliary.Basis.Factor

@[expose] public section

/-! # Read conjugation without assuming compatible inverse lifts -/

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

open Node.Summand.Assembly.Primary
variable (r : Read Γ d)
include r

theorem Read.backward (g : ∀ i, (s i).G)
    (hg : Scan.Table Γ (fun i => (s i).old (g i))) :
    BasisRAM.Map Γ (fun i => (d i).d.c) (fun i => (d i).d.c)
      (fun i => ((d i).ρ.act (g i)).symm.toLinearMap.restrictScalars (ZMod (s i).p)) := by
  refine (BasisRAM.Map.identity r.left.base).factor (r.linear g hg)
    (fun i => ((d i).ρ.act (g i)).injective) _ ?_
  exact fun i x => (((d i).ρ.act (g i)).apply_symm_apply x).symm

theorem Read.conjugate (g : ∀ i, (s i).G)
    (hg : Scan.Table Γ (fun i => (s i).old (g i))) :
    BasisRAM.Map Γ (fun i => (d i).d.opRows) (fun i => (d i).d.opRows)
      (fun i => (d i).conjugation.act (g i)) := by
  have f := r.left.toRead.inclusion
  refine (f.thenMap (Operators.sandwich (r.linear g hg) (r.backward g hg))).factor f
    (fun i => (d i).d.included) _ ?_
  intro i T
  apply LinearMap.ext
  intro x
  exact ((d i).ρ.conjugation_apply (g i) T x).symm

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
