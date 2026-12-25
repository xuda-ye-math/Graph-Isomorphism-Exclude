module

public import Isomorphism.LogSquared.FrameRAM.StrataArchiveSize

@[expose] public section

/-! # Submitting the complete packet and reading back the original coset -/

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

open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

theorem fee (c : Archive) : c.page.initial.fee = c.rate.price c.original := rfl

theorem nonempty (c : Archive) : c.page.chart ≠ [] := by
  have ne (x y : Bits) : GI.RAM.Auxiliary.SingleExponential.Double.join x y ≠ [] := by
    intro e
    have t := congrArg List.length e
    rw [GI.RAM.Auxiliary.SingleExponential.Double.join,List.length_append,
      Replay.wrap,List.length_append,Codec.nat_length,List.length_nil] at t
    omega
  exact ne _ _

theorem Decoded.initialWord (h : Decoded Γ b) :
    Word Γ (fun i => (b i).page.initial.arg) :=
  Dual.initialWord (x := fun i => (b i).page) h.visible h.save h.scalar

theorem post (c : Archive) : c.page.initial.post = replies c.original := by
  change replies c.node = _
  unfold replies
  have e : c.node.solutions = c.original.solutions := c.same
  rw [e]
  rfl

theorem submit (h : Decoded Γ b) (f : α → Policy) :
    ∃ z : ∀ i, Stack.Reply (b i).original.solutions,
      Stage Γ (fun i => dialogue (f i) [(b i).page.initial])
        (fun i => (b i).original.output (z i).answer) := by
  have valid : ∀ i, Cascade.answer (f i) (b i).page.initial ∈ replies (b i).original := by
    intro i
    rw [← post]
    exact (f i _).property
  change ∀ i, ∃ z : Stack.Reply (b i).original.solutions,
    (b i).original.output z.answer = Cascade.answer (f i) (b i).page.initial at valid
  choose z hz using valid
  refine ⟨z,?_⟩
  exact Cascade.weaken (ask (t := fun i => (b i).page.initial) f h.initialWord)
    (fun _ => rfl) (fun i => (hz i).symm)

end Archive

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
