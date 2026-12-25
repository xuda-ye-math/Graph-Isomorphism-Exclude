module

public import Isomorphism.LogSquared.FrameRAM.AffineSuccess

@[expose] public section

/-! # The complete comparison after the slice solver, including failure -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

variable {u : ∀ i, Stacks.Host (G i)}

namespace Frame
variable (h : Frame Γ d u)
include h

variable [∀ i, Finite (G i)]

variable (r : ∀ i, Stack.Reply (Record.labels (M := M i)))
    (hw : Word Γ (fun i => Solvable.reply (u i).act (r i).answer))
    (next : Next Γ d u)
include hw next

open scoped _root_.Classical

theorem finish : Delivered Γ M u := by
  apply Delivered.split (P := fun i => (r i).answer = none)
    (Solvable.absent (fun i => (u i).act) (fun i => (r i).answer) hw)
  · exact ⟨fun i => Data.failed (r i.val) i.property,Word.bit _ false⟩
  let e := @Subtype.val α (fun i => (r i).answer ≠ none)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  choose c he using fun i : {i // (r i).answer ≠ none} =>
    Option.ne_none_iff_exists'.mp i.property
  exact (h.pull inc).success (fun i => r (e i)) (hw.reindex e)
    (fun f => next (e ∘ f)) c he

end Frame
end Bands

end GI.LogSquared.FrameRAM
end
