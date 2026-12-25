module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill
public import Isomorphism.LogSquared.FrameRAM.CascadeDualCoverSolve

@[expose] public section

/-! # Run every translated subgroup problem and merge complete answers -/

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

theorem Read.cover (r : Read Γ s) (K : ∀ i, Subgroup (s i).G) (z : ∀ i, Seeds (K i))
    (l : ∀ i, List (s i).G) (hl : PermList Γ (fun i => (l i).map (s i).old))
    (cov : ∀ i, Covers (K i) (l i)) (cl : ∀ i, TernaryClosed (A i))
    (one : ∀ i, m i ≤ n i) (cost : ∀ i, (l i).length * m i ≤ n i)
    (call : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, (s (e i)).G, Scan.Table Δ (fun i => (s (e i)).old (g i)) →
        Bill Δ (fun i => (s (e i)).restrict (K (e i)) (z (e i))) (m ∘ e)
          (fun i => Response.shifted (K (e i)) (A (e i)) (g i))) :
    Bill Γ s n A := by
  constructor
  intro c w N U hn b le f
  apply Paid.widen (m := fun i => (l i).length * m i) _ cost
  refine Response.cover (G := fun i => (s i).G) (n := fun i => (s i).a.degree)
    (c := c) (w := w) (f := f) (m := m) (A := A) (fun i => (s i).old) K l
    (fun i => (s i).faithful) r.degree hl cov cl ?_
  intro β Δ e inc g hg
  exact (call inc g hg).run (c := c ∘ e) (w := w ∘ e) (U := U ∘ e) (hn.weaken inc)
    (fun i => b (e i)) (fun i => (one (e i)).trans (le (e i))) (f ∘ e)
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
