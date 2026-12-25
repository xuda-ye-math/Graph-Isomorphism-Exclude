module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualResponse
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Recover the shifted solution set without spending an additional query -/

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

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.FiniteAlgebra.Dispatch
variable {c : α → Control} {w : α → ℕ} {f : α → Policy} {m n : α → ℕ}
  {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
  {p : ∀ i, G i →* Perm (n i)} {A : ∀ i, Set (G i)}

theorem Response.shift (j : ∀ i, H i →* G i) (x : ∀ i, G i)
    (hn : Num Γ n) (hx : Scan.Table Γ (fun i => p i (x i)))
    {B : ∀ i, Set (H i)} (h : Response Γ c w f m (fun i => (p i).comp (j i)) B)
    (he : ∀ i, (fun g => j i g * x i) '' B i = A i) : Response Γ c w f m p A := by
  apply Paid.after h
  intro y
  let z := fun i => (y i).val
  let Ω := Γ.adjoin (fun i => Solvable.reply ((p i).comp (j i)) (z i))
  have t : Inclusion Γ Ω id := ⟨some,fun _ _ => rfl⟩
  exact ⟨fun i => ⟨Result.shift (j i) (x i) (z i),by
      rw [Result.shift_exact,show answers (z i) = B i from (y i).property,he]⟩,
    sharedShift (Γ := Ω) p j x z (hn.weaken t) (Word.weaken hx t) (Word.input Ω none)⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
