module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutComparison

@[expose] public section

/-! # Interface for central-by-primary descent on a measured input -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
namespace Comparison

variable {α : Type}

/-- The magnitude bound is readable. The central quotient and its map are used
only to certify the algorithm on the two permutation domains. -/
structure Ready (Γ : Formula.Context α) (t : α → Comparison) : Prop where
  joint : Junction.Read Γ (fun i => (t i).a)
  data : Data Γ (fun i => (t i).node)
  ring : Nonunit.Visible Γ (fun i => (t i).node.scalarBasis)
  thin : ∀ i, (t i).node.Thin
  size : ∃ L, Num Γ L ∧ ∀ i, (t i).a.M ≤ L i

def Kernel : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {t : α → Comparison}, Ready Γ t →
    ∀ {c : α → Control} {w N U : α → ℕ}, Num Γ N →
      (∀ i, Board.Warrant (t i).q (c i) (w i) (N i) (U i)) →
      (∀ i, (t i).bound ≤ U i) → (∀ i, 0 < (t i).m) →
      ∀ f : α → Policy, Response Γ c w f (fun i => (t i).bound) (fun i => (t i).old)
        (fun i => (t i).node.solutions)

end Comparison
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
