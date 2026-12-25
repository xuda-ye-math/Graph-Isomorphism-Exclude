module

public import Isomorphism.LogSquared.FrameRAM.Node

@[expose] public section

/-! # Read the presence bit, generators and representative from a single saved answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.FiniteAlgebra.Dispatch
variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}

theorem sharedShift (u : ∀ i, G i →* Perm (n i))
    (f : ∀ i, H i →* G i) (x : ∀ i, G i) (z : ∀ i, Option (GeneratorCoset (H i)))
    (hn : Num Γ n) (hx : Scan.Table Γ (fun i => u i (x i)))
    (hz : Word Γ (fun i => Solvable.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) (Result.shift (f i) (x i) (z i))) := by
  apply hz.letWord
  exact Solvable.shift u f x z (hn.ones.pull id some (fun _ _ => rfl))
    (Word.pull hx id some (fun _ _ => rfl)) (Word.input
      (Γ.adjoin fun i => Solvable.reply ((u i).comp (f i)) (z i)) none)

end GI.LogSquared.FrameRAM
end
