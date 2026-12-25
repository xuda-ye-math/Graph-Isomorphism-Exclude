module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationPrincipal
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationShiftRead

@[expose] public section

/-! # Display the two affine origins over the effective field -/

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
variable (h : Read Γ d)
include h

theorem Read.transport (a : ∀ i, (d i).Central) (live : ∀ i, ¬(d i).silent)
    (l : ∀ i, List (s i).G) (hl : ∀ i, listGroup (l i) = (d i).periods)
    (hw : PermList Γ (fun i => (l i).map (s i).old))
    (v : ∀ i, (d i).V) (hv : Word Γ (fun i => BasisRAM.vector (d i).b (v i))) :
    VectorCase.Read Γ (s := s) (fun i => (d i).transport (a i) (live i) (l i) (hl i) (v i)) := by
  have z := h.displacements l hw
  have t : Split Γ (fun i => (d i).trim (l i) (hl i)) := ⟨h,z⟩
  have p : Plane.Display Γ (d := fun i => (d i).plane (a i) (live i))
      (fun i => (d i).flat (a i) (live i) (l i) (hl i)) :=
    ⟨h.operatorList.field (fun i => (d i).field (a i) (live i)),z⟩
  have y : Word Γ (fun i => BasisRAM.vector (d i).b ((d i).y + v i)) :=
    (Elimination.sub_row h.base.prime h.target (Elimination.neg_row h.base.prime hv)).congr
      (fun i => by rw [sub_neg_eq_add])
  refine VectorCase.present h.source p.up (t.projection.apply _ hv) (t.projection.apply _ y) ?_
  intro β Δ e inc g x hg hx
  exact (t.up.action inc g hg).apply x hx
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
