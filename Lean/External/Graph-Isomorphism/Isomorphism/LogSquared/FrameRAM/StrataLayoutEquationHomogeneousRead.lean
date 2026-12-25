module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationHomogeneous

@[expose] public section

/-! # Compute the homogeneous action and the two marked vectors -/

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
namespace Read
variable (h : Read Γ d)
include h

open LinearizationRAM

theorem view : Homogeneous.Call.View Γ (fun i => (d i).call) := by
  have u := (Homogeneous.ground h.base.prime).one
  refine ⟨h.base.prime,h.base.size,h.source.degree,h.source.seeds,?_,?_,?_⟩
  · exact Product.pair (Elimination.zero_row _ h.base.width) u
  · exact Product.pair h.target u
  intro β Δ e inc g x hg hx
  dsimp only [call,Session.route] at g x hg hx ⊢
  have b := h.base.weaken inc
  obtain ⟨v,r⟩ := LinearizationRAM.Product.split (b := fun i => Double.Base.prime (s (e i)).p)
    b (v := x) hx
  exact LinearizationRAM.Product.pair
    (Homogeneous.add b ((h.action inc g hg).apply _ v) (h.change inc g hg) r) r

attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower

theorem input : Data Γ (fun i => (d i).piece.node) := by
  have u := h.view.data
  exact ⟨u.field,u.n,u.m,u.degree,u.seeds,u.left,u.right,@u.move,@u.applyCoeff⟩
end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
