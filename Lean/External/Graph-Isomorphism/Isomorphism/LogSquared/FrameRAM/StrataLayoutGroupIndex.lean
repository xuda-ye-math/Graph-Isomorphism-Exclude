module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupEnumerate
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupCompact
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupCover

@[expose] public section

/-! # Construct a subgroup with a small-index certificate -/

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

variable (r : Read Γ s) (K : ∀ i, Subgroup (s i).G)
    (t : RowScan.Test (fun i => (s i).old) K Γ)
    (h : ∀ i, (K i).index ≤ (s i).M)
include r t h

theorem Read.indexed : ∃ (z : ∀ i, Seeds (K i)) (l : ∀ i, List (s i).G),
    Read Γ (fun i => (s i).restrict (K i) (z i)) ∧
    PermList Γ (fun i => (l i).map (s i).old) ∧ (∀ i, Covers (K i) (l i)) ∧
    (∀ i, (l i).length = (K i).index) := by
  obtain ⟨L,hl,le⟩ := r.size
  obtain ⟨b,l,e,c,f,u,v⟩ := enumerate (fun i => (s i).old) r.degree
    (fun i => (s i).seeds.entries) (fun i => (s i).seeds.top) r.seeds K t hl
    (fun i => (h i).trans (le i))
  exact ⟨fun i => Session.compact _ (s i).faithful _ _ (e i), l, r.compact K b e u,v,c,f⟩

theorem Read.batches (cl : ∀ i, TernaryClosed (A i))
    (cost : ∀ i, (s i).M * m i ≤ n i)
    (call : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (z : ∀ i, Seeds (K (e i))) (g : ∀ i, (s (e i)).G),
        Scan.Table Δ (fun i => (s (e i)).old (g i)) →
        Read Δ (fun i => (s (e i)).restrict (K (e i)) (z i)) →
        Bill Δ (fun i => (s (e i)).restrict (K (e i)) (z i)) (m ∘ e)
          (fun i => Response.shifted (K (e i)) (A (e i)) (g i))) :
    Bill Γ s n A := by
  obtain ⟨z,l,b,u,c,f⟩ := r.indexed K t h
  exact r.cover K z l u c cl (fun i => (Nat.le_mul_of_pos_left _ (s i).pos).trans (cost i))
    (fun i => (Nat.mul_le_mul_right _ ((f i).le.trans (h i))).trans (cost i))
    (fun {β Δ e} inc g hg => call inc (fun i => z (e i)) g hg (b.pull inc))
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
