module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupTail
public import Isomorphism.LogSquared.FrameRAM.CascadeDualShift

@[expose] public section

/-! # Pull a paid transporter back along a success coset -/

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
open Blocks.Sections
namespace Session
variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {A D : ∀ i, Set (s i).G} {m n : α → ℕ}

theorem Bill.shift (h : Read Γ s) (c : ∀ i, GeneratorCoset (s i).G)
    (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (sub : ∀ i, A i ⊆ answers (some (c i)))
    (t : Bill Γ (fun i => (s i).tail (c i)) m
      (fun i => (s i).onto (c i) ⁻¹' A i)) : Bill Γ s m A := by
  constructor
  intro g w N U hn b bound f
  exact Response.shift (fun i => (Tail.group (c i)).subtype) (fun i => (c i).rep) h.degree hr
    (t.run hn b bound f) (fun i => (s i).cover (c i) (sub i))
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
