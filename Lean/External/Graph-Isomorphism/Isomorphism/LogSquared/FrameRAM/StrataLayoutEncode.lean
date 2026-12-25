module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrders

@[expose] public section

/-! # Encoding a complete replacement independent of the semantic group names -/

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
namespace Board
namespace Read
variable {α : Type} {Γ : Formula.Context α} {q : α → Board}
variable (h : Read Γ q)
include h
variable {m : α → ℕ} {X : α → Type}
    (j : ∀ i, Cyclic (ZMod (q i).p) (q i).G (m i) (X i))
    (v : ∀ i, Bases ((q i).entry (j i)))

abbrev shapes (q : α → Board) {m : α → ℕ} {X : α → Type}
    (j : ∀ i, Cyclic (ZMod (q i).p) (q i).G (m i) (X i))
    (v : ∀ i, Bases ((q i).entry (j i))) :=
  fun i => ((q i).stack (j i) (v i)).panel

theorem marks : Numbered.Tables (shapes q j v) Γ (fun i => (q i).target)
    (fun i => (q i).letter (j i) (v i)) := by
  refine ⟨h.front.names,h.front.tests,?_,?_,?_⟩
  · intro β Δ e inc k hk
    exact (h.front.access inc k hk).toRead.one
  · intro β Δ e inc x ht
    exact h.front.vector inc (fun i => (x i).1) ht (fun i => (x i).2)
  intro β Δ e inc x ht
  exact h.front.form inc (fun i => (x i).1) ht (fun i => (x i).2)

variable {N : α → ℕ} (s : ∀ i, (q i).Sized (j i) (v i) (N i)) (k : α → ℕ)
set_option maxHeartbeats 500000 in
theorem decoded (hn : Num Γ N) (task : Packet.Read Γ (shapes q j v)) :
    Archive.Decoded Γ (fun i => (q i).pack (j i) (v i) (s i) (k i)) := by
  refine ⟨hn,h.prime,h.cutoff,h.capNum,h.directory,
    Numbered.writeMarks h.order (h.marks j v),⟨h.front.count,?_⟩,h.back.pool,task⟩
  intro β Δ e inc z hz
  exact h.front.access inc (fun i => (q (e i)).d.sites.rows.get (z i))
    (hz.congr fun i => (Roster.rank_at _ (z i)).symm)

end Read
end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
