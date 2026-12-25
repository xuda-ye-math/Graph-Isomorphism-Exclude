module

public import Isomorphism.LogSquared.FrameRAM.RadicalRoute

@[expose] public section

/-! # Convert the sum of the observed grades to the row budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections FrameTree.Levels
namespace RadicalPass

namespace Route
variable {a : α → Job} {b : α → ℕ} (f : ∀ i, Route (a i) (b i))

theorem limit (i : α) {m w : ℕ} (hm : finrank (a i).K (a i).V ≤ m)
    (hb : b i ≤ 2^w) :
    squares (dims f i) ≤ 5*m^2*2^w ∧ ∀ n ∈ dims f i, n ≤ m := by
  obtain ⟨hs,hn⟩ := price f i
  have ht : 1 ≤ 2^w := Nat.one_le_two_pow
  refine ⟨hs.trans ?_,fun n h => (hn n h).trans hm⟩
  calc
    _ ≤ (5*2^w)*m^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hm 2)
    _ = _ := by ring

end Route

end RadicalPass

end GI.LogSquared.FrameRAM
end
