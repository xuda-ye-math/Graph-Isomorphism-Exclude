module

public import Isomorphism.LogSquared.FrameRAM.ChannelRead

@[expose] public section

/-! # Bind a recursive reply before reading its tag and its two payloads -/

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
open GI.RAM.ShortRead GI.Service GI.FiniteAlgebra.Dispatch
namespace Channel
variable {u : α → Channel}

theorem Read.once (h : Read Γ u) (r : ∀ i, Option (GeneratorCoset (u i).H))
    (hr : Word Γ (fun i => Pullback.reply (u i).q (r i))) :
    Word Γ (fun i => Pullback.reply (u i).p ((u i).back (r i))) := by
  let Ω := Γ.adjoin (fun i => Pullback.reply (u i).q (r i))
  have inc : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  exact hr.letWord ((h.pull inc).restore r (Word.input Ω none))
end Channel

end Node

end GI.LogSquared.FrameRAM
end
