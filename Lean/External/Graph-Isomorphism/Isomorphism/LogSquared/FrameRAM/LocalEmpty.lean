module

public import Isomorphism.LogSquared.FrameRAM.LocalRestore

@[expose] public section

/-! # The initial chart has no passive sites -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
theorem vacuous {β : Type} {Δ : Formula.Context β} {n : β → ℕ}
    (f : β → False) : Num Δ n :=
  (Num.const Δ 0).congr fun i => False.elim (f i)

theorem vacant {z : α → Tables} (h : α → False) : Seen Γ z := by
  refine ⟨⟨vacuous h,vacuous h,?_,?_,?_,?_⟩,vacuous h,?_⟩
  · intro β Δ e _ _ _ _ _ _ _
    exact vacuous (h ∘ e)
  · intro β Δ e _ _ _ _ _ _ _
    exact vacuous (h ∘ e)
  · intro β Δ e _ _ _ _ _
    exact vacuous (h ∘ e)
  · intro β Δ e _ _ _ _ _ _ _
    exact vacuous (h ∘ e)
  · intro β Δ e _ _ _ _ _
    exact vacuous (h ∘ e)

theorem nilRead : ListRead Γ (fun _ => []) := by
  refine ⟨Num.const Γ 0,?_⟩
  intro β Δ e inc j _
  exact vacant fun i => Fin.elim0 (j i)
end Local

end Node

end GI.LogSquared.FrameRAM
end
