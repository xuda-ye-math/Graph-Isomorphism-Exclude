module

public import Isomorphism.LogSquared.FrameRAM.CascadeDifference

@[expose] public section

/-! # The failed, flat and positive affine branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Sheet
open GI.RAM.Auxiliary.SingleExponential.Double
variable {r : α → Root} {b : α → Sheet} {p : ∀ i, (b i).node.Model}
variable {x : ∀ i, (b i).Mark} {a : ∀ i, Sheet.Anchor (x i) (p i)}

open Blocks
variable (f : α → Policy) (h : Bridge Γ r b p) (v : Diagram Γ a)
    (y : ∀ i, Stack.Reply (Bands.Record.labels (M := (a i).layer)))
    (w : Word Γ (fun i => Solvable.reply (a i).host.act (y i).answer))
include h v w

theorem success (c : ∀ i, GeneratorCoset (a i).G) (he : ∀ i, (y i).answer = some (c i)) :
    Change Γ r b a f y := by
  let ht := fun i => Sections.height (b i).node.Z (Bands.Data.factor (a i).layer)
  apply branch (P := fun i => ht i = 0) (bit_eq_num (v.band.height v.source) (Num.const Γ 0))
  · let e := @Subtype.val α (fun i => ht i = 0)
    refine ⟨fun _ => [],fun i => (a i.val).z.d.level (c i.val) (y i.val) (he i.val) i.property,?_,
      fun _ => Bill.empty⟩
    exact done ((w.reindex e).congr fun i => congrArg (Solvable.reply (a i.val).host.act) (he i.val))
  let e := @Subtype.val α (fun i => ht i ≠ 0)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact difference (b := b ∘ e) (a := fun i => a (e i)) (f ∘ e) (h.pull inc) (v.pull inc)
    (fun i => y (e i)) (w.reindex e) (fun i => c (e i)) (fun i => he (e i))
    (fun i => Nat.pos_of_ne_zero i.property)

theorem correction : Change Γ r b a f y := by
  apply branch (P := fun i => (y i).answer = none)
    (Solvable.absent (fun i => (a i).host.act) (fun i => (y i).answer) w)
  · exact ⟨fun _ => [],fun i => Bands.Data.failed (y i.val) i.property,
      done (Word.bit _ false),fun _ => Bill.empty⟩
  let e := @Subtype.val α (fun i => (y i).answer ≠ none)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  choose c he using fun i : {i // (y i).answer ≠ none} =>
    Option.ne_none_iff_exists'.mp i.property
  exact success (b := b ∘ e) (a := fun i => a (e i)) (f ∘ e) (h.pull inc) (v.pull inc)
    (fun i => y (e i)) (w.reindex e) c he
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
