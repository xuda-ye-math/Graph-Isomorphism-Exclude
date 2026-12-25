module

public import Isomorphism.LogSquared.FrameRAM.ReadingFirst

@[expose] public section

/-! # Selecting actual group elements gives exactly the prescribed quotient transporters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Readings
open Blocks
variable {F H I X : Type} [Field F] [Group H] [DecidableEq I]
    (D : Centers F H I) (i j : I) [DecidableEq (Iso D i j)]
    (π : X → H) (xs : List X)

theorem projection :
    (selected (readArrow D i j ∘ π) xs).map π = reps D i j (xs.map π) := by
  let f := readArrow D i j ∘ π
  let T := fun a : Option (Iso D i j) => (a.map (transporter D i j (xs.map π))).getD 1
  have e : (xs.map π).filterMap (readArrow D i j) = xs.filterMap f := by
    rw [List.filterMap_map]
  rw [Blocks.reps,Blocks.choices,e]
  apply selected_map f xs π T
  intro x hx
  obtain ⟨y,hy⟩ := defined f xs x hx
  have z := (skip f xs x y hy).trans (found f xs x hx)
  rw [hy]
  change π (pick f xs x) = transporter D i j (xs.map π) y
  rw [transporter,List.find?_map]
  have p : (fun g => decide (readArrow D i j g = some y)) ∘ π = sameKey f x := by
    funext u
    simp only [sameKey,hy,Function.comp_apply]
    rfl
  rw [p,z]
  rfl

end Readings

end GI.LogSquared.FrameRAM
end
