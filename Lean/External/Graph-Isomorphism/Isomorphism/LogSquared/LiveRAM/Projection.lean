module

public import Isomorphism.LogSquared.LiveRAM.Facts

@[expose] public section

/-! # The projected player needs only the top reply on the selected branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {ι : Type} {d : ι → ℕ} {C : ι → Contracts} {rest : ι → Bits}

def High (d : ι → ℕ) (C : ι → Contracts) (rest : ι → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (p : β → Site d C), RawPlay.Read Δ p rest →
    ∀ only : ∀ i, (p i).only, Word Δ (fun i => (p i).projected (only i)) →
    ∀ a : ∀ i, ((p i).through (only i)).frame.Raw,
      (∀ i, (C (p i).i).top (p i).v.x (p i).job (p i).request (only i) (a i) (p i).s) →
      Plays Δ (fun i => (p i).s) (fun i => (p i).response (only i) (a i))

theorem high (run : High d C rest) : RawPlay.Projected (scheme d C) rest 0 := by
  intro β Δ p data only hw
  choose a eq ok using fun i => projected (p i) (only i)
  exact ⟨a,eq,run p data only hw a ok⟩

end GI.LogSquared.Wide.Wire.LivePlay
end
