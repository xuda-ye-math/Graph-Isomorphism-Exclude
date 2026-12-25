module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupShift
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupContinue
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroupTrivial

@[expose] public section

/-! # Refine a comparison only inside the subgroup of the first reply -/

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

theorem Bill.bind (h : Bill Γ s m A) (k : Read Γ s)
    (sub : ∀ i, D i ⊆ A i)
    (run : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ c : ∀ i, GeneratorCoset (s (e i)).G,
        (∀ i, answers (some (c i)) = A (e i)) →
        Scan.Table Δ (fun i => (s (e i)).old (c i).rep) →
        Read Δ (fun i => (s (e i)).tail (c i)) →
        Bill Δ (fun i => (s (e i)).tail (c i)) (n ∘ e)
          (fun i => (s (e i)).onto (c i) ⁻¹' D (e i))) :
    Bill Γ s (fun i => m i + n i) D := by
  apply h.next
  intro Ω t r q rd
  apply Bill.split (P := fun i => r i = none)
    (Solvable.absent (fun i => (s i).old) r rd)
  · apply Bill.empty
    intro i
    have b := sub i.val
    rw [← q,i.property] at b
    exact Set.eq_empty_of_subset_empty b
  let β := {i // r i ≠ none}
  let e := @Subtype.val α (fun i => r i ≠ none)
  let Δ := Ω.reindex e
  have j : Inclusion Γ Δ e := ⟨t.port,fun z i => t.value z (e i)⟩
  choose c hc using fun i : β => Option.ne_none_iff_exists'.mp i.property
  have v : Word Δ (fun i => Solvable.reply (s (e i)).old (some (c i))) :=
    (rd.reindex e).congr (fun i => congrArg (Solvable.reply _) (hc i))
  have a := k.pull j
  obtain ⟨l,b⟩ := Solvable.parts (fun i => (s (e i)).old) (fun i => some (c i)) a.degree v
  have full (i : β) : answers (some (c i)) = A (e i) :=
    (congrArg answers (hc i).symm).trans (q _)
  exact Bill.shift a c b (fun i => (sub (e i)).trans (full i).ge)
    (run j c full b (a.tail c l))
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
