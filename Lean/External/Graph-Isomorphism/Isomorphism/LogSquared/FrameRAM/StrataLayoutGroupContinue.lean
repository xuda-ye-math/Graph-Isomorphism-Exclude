module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupBill

@[expose] public section

/-! # Add the prices of two successive exact comparisons -/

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

theorem Bill.next (h : Bill Γ s m A)
    (run : ∀ {Ω : Formula.Context α}, Inclusion Γ Ω id →
      ∀ z : ∀ i, Option (GeneratorCoset (s i).G),
        (∀ i, answers (z i) = A i) →
        Word Ω (fun i => Solvable.reply (s i).old (z i)) → Bill Ω s n D) :
    Bill Γ s (fun i => m i + n i) D := by
  constructor
  intro g w N U hn b bound f
  have left : ∀ i, m i ≤ U i := fun i => (Nat.le_add_right _ _).trans (bound i)
  have right : ∀ i, n i ≤ U i := fun i => (Nat.le_add_left _ _).trans (bound i)
  apply Paid.bind (h.run hn b left f)
  intro y
  let Ω := Γ.adjoin (fun i => Solvable.reply (s i).old (y i).val)
  have a : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  exact (run a (fun i => (y i).val) (fun i => (y i).property) (Word.input Ω none)).run
    (hn.weaken a) b right f
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
