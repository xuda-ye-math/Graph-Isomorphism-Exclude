module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutEquationRestrict

@[expose] public section

/-! # Read the residual equation on a success coset -/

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
variable {α : Type} {Γ : Formula.Context α}
variable {s : α → Session} {d : ∀ i, Equation (s i)}
namespace Read
variable (h : Read Γ d)
include h

theorem moved (t : ∀ i, (s i).G)
    (ht : Scan.Table Γ (fun i => (s i).old (t i))) :
    Word Γ (fun i => BasisRAM.vector (d i).b ((d i).moved (t i))) := by
  have inc : Inclusion Γ Γ id := ⟨id, fun _ _ => rfl⟩
  have v : Scan.Table Γ (fun i => (s i).old (t i)⁻¹) :=
    Word.congr (ht.inv h.source.degree) fun i => by simp only [map_inv]
  have x := (h.action inc (fun i => (t i)⁻¹) v).apply _ h.target
  have y := h.change inc (fun i => (t i)⁻¹) v
  exact (Elimination.sub_row h.base.prime x (Elimination.neg_row h.base.prime y)).congr
    fun _ => by rw [sub_neg_eq_add]; rfl

theorem tail (c : ∀ i, GeneratorCoset (s i).G)
    (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (u : Session.Read Γ (fun i => (s i).tail (c i))) :
    Read Γ (fun i => (d i).tail (c i)) := by
  refine ⟨u,h.base,h.moved _ hr,?_,?_⟩
  · intro β Δ e inc g hg
    exact h.action inc (fun i => (g i : Tail.group (c (e i))).val) hg
  intro β Δ e inc g hg
  exact h.change inc (fun i => (g i : Tail.group (c (e i))).val) hg

end Read
end Equation
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
