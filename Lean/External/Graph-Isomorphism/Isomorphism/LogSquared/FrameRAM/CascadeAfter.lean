module

public import Isomorphism.LogSquared.FrameRAM.CascadeBind

@[expose] public section

/-! # Eliminate a computed word used by the continuation -/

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
variable {s : α → Script} {w y : α → Bits}

theorem after (h : Stage Γ s w) (hw : Word (Γ.adjoin w) y) : Stage Γ s y :=
  weaken (bind h (done hw)) (fun _ => List.append_nil _) (fun _ => rfl)

theorem extend (h : Word Γ w) (k : Stage (Γ.adjoin w) s y) : Stage Γ s y :=
  weaken (bind (done h) k) (fun _ => rfl) (fun _ => rfl)

theorem unbind {β : Type} {Δ : Formula.Context β} {g : β → α}
    (h : Stage (Γ.adjoin w) s y) (j : Inclusion Γ Δ g) (u : Word Δ (w ∘ g)) :
    Plays Δ (s ∘ g) (y ∘ g) := by
  have t : Stage Δ (s ∘ g) (y ∘ g) := reduce j u h
  exact t (e := id) (Δ := Δ) ⟨id,fun _ _ => rfl⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
