module

public import GIReduce.LogSquared.Positions.BlockCache

@[expose] public section

/-!
# Fetch a previously stored answer for a quotient label without a new comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F H I : Type} [Field F] [Group H] (D : Centers F H I)
    [DecidableEq I] [∀ i j, DecidableEq (Iso D i j)] (s : List H)
variable (P : Shape I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (l : List I) {L X : Type} [Group L] (π : L →* H)
    (ρ : RightAction L X) (x y : I → X)

variable (M : Table I H L) (hs : ∀ g, g ∈ s) (hl : ∀ i, i ∈ l)
    (hm : Exact D s P l π ρ x y M)

def fetch (i j : I) (u : H) :=
  let a := readArrow D i j u
  M.find? fun z => decide (z.1.1 = i ∧ z.1.2.1 = j ∧ readArrow D i j z.1.2.2 = a)

include hs hl hm in
theorem fetch_some (i j : I) (u : H) (hu : D.W.act i u = j) (hr : P.run i j) :
    ∃ z, fetch D M i j u = some z := by
  unfold fetch
  dsimp only
  obtain ⟨t,ht,he⟩ := rep_covers D i j s hs u hu
  have hx := (calls_iff D s P l i j t).mpr ⟨hl i,hl j,hr,ht⟩
  rw [← hm.1] at hx
  obtain ⟨z,hz,hk⟩ := List.mem_map.mp hx
  apply Option.isSome_iff_exists.mp
  rw [List.find?_isSome]
  exact ⟨z,hz,decide_eq_true (by rw [hk]; exact ⟨rfl,rfl,he⟩)⟩

include hm in
theorem fetch_spec (i j : I) (u : H) {z : Request I H × Option (GeneratorCoset L)}
    (hz : fetch D M i j u = some z) :
    answers z.2 = arrowSet D i j π ρ x y u ∧ BudgetTest.Short z.2 := by
  have ha := List.find?_some hz
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true ha
  obtain ⟨he,hb⟩ := hm.2 z (List.mem_of_find?_eq_some hz)
  rw [h₁,h₂] at he
  unfold arrowSet at he ⊢
  rw [h₃] at he
  exact ⟨he,hb⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

