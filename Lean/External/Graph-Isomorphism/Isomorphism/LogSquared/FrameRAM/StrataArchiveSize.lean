module

public import Isomorphism.LogSquared.FrameRAM.StrataArchiveLoaded

@[expose] public section

/-! # A polynomial page bound in a single global storage parameter -/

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
namespace Archive
variable {α : Type} {Γ : Formula.Context α} {b : α → Archive}

structure Within (E : ℕ) (c : Archive) : Prop where
  radius : c.N ≤ E
  cutoff : c.shape.z.M ≤ E
  cap : 2^c.shape.z.M ≤ E
  marks : Numbered.FitsMarks c.original c.shape.front c.letters E
  retained : c.shape.back.sites.rows.length ≤ E
  groups : ∀ j, (c.shape.back.labels j).rows.length ≤ E
  front : ∀ j, Small E (c.activeDeck j)
  count : c.inventory.pool.length ≤ E
  back : ∀ j, Small E (c.inventory.pool.get j)

variable {E : ℕ} {c : Archive} (h : Within E c)
include h

set_option maxHeartbeats 400000 in
theorem Within.bytes : c.chart.length ≤ E^35 := by
  have f := c.bounded.floor.trans h.radius
  have narrow {x : ℕ} (e : x ≤ E) : (ones x).length ≤ E^1 := by simpa
  have params := Size.joined f
    (Size.joined f (narrow h.radius) (narrow (c.bounded.prime.trans h.radius)))
    (Size.joined f (narrow h.cutoff) (narrow h.cap))
  have order := Size.joined f (sizeKeys c.shape.back f h.retained h.groups)
    (Numbered.marks_size _ _ _ f h.marks)
  have group := Size.joined f (sizeBundle (p := c.activeDeck) f h.marks.count h.front)
    (sizeBundle (p := c.inventory.pool.get) f h.count h.back)
  have task := (c.bounded.stored c.pos).trans (Nat.pow_le_pow_left h.radius 32)
  exact Size.joined f params (Size.joined f order (Size.joined f group task))

omit h in
def roomFor (m : ℕ) := 2*m^35 + 1 + (m^40 + capacity m (m*m))

omit h in
theorem roomFor_num {m : α → ℕ} (u : Num Γ m) : Num Γ (fun i => roomFor (m i)) :=
  (((Num.const Γ 2).mul (Cap.fixed_power u 35)).add (Num.const Γ 1)).add
    ((Cap.fixed_power u 40).add (capacity_num u (u.mul u)))

theorem Within.space : c.page.space ≤ roomFor E := by
  have d : c.node.degree ≤ E := (Nat.le_succ _).trans (c.bounded.labels.trans h.radius)
  apply Nat.add_le_add _ (Nat.add_le_add (Nat.pow_le_pow_left h.radius 40) _)
  · rw [Page.header,Driver.frame_length]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 h.bytes) le_rfl
  change capacity c.node.degree (c.node.degree*c.node.degree) ≤ capacity E (E*E)
  unfold Node.capacity Atom.Probe.space
  gcongr

end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
