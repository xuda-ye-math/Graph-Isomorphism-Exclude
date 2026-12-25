module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupRead
public import Isomorphism.LogSquared.FrameRAM.CoverLists

@[expose] public section

/-! # Compute coset lists without reading the exact index -/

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
variable {α : Type} {Γ : Formula.Context α} {G : α → Type}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] {n : α → ℕ}

open GI.LogSquared.Coordinates

theorem enumerate (p : ∀ i, G i →* Perm (n i)) (hn : Num Γ n) (z : ∀ i, List (G i))
    (hz : ∀ i, listGroup (z i) = ⊤) (w : PermList Γ (fun i => (z i).map (p i)))
    (K : ∀ i, Subgroup (G i)) (t : RowScan.Test p K Γ)
    {cap : α → ℕ} (hc : Num Γ cap) (hi : ∀ i, (K i).index ≤ cap i) :
    ∃ b l : ∀ i, List (G i), (∀ i, listGroup (b i) = K i) ∧
      (∀ i, Covers (K i) (l i)) ∧ (∀ i, (l i).length = (K i).index) ∧
      PermList Γ (fun i => (b i).map (p i)) ∧ PermList Γ (fun i => (l i).map (p i)) := by
  let check := fun i (g : G i) => decide (g ∈ K i)
  have ok : ∀ i g, check i g = true ↔ g ∈ K i := fun _ _ => decide_eq_true_iff
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => cosets (K i))
      (fun _ => QuotientGroup.mk 1) p := RowScan.matchesOfTest p hn K t
  refine ⟨fun i => smallGenerators (K i) (check i) (ok i) (z i) (cap i),
    fun i => tails (K i) (check i) (ok i) (z i) (cap i),
    fun i => (smallGenerators_spec _ _ (ok i) _ _ (hz i) (hi i)).1,
    fun i => (tails_spec _ _ (ok i) _ _ (hz i) (hi i)).2,?_,
    Solvable.Selection.small_word K _ _ check ok hn hc w hi hm,
    Solvable.Selection.tails_word K _ _ check ok hn hc w hi hm⟩
  intro i
  have ho := RightCosets.output (K i) _ (ok i) (z i) (cap i) (hz i) (hi i)
  exact RightCosets.count (K i) ho.distinct ho.covers
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
