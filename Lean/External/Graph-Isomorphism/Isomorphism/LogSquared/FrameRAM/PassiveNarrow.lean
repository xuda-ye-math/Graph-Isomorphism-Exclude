module

public import Isomorphism.LogSquared.FrameRAM.PassiveIndex

@[expose] public section

/-! # A direct terminal solver for total width at most the radius times its eighth root -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open Profile.Layout DualAxis
variable {r W u : α → ℕ}

def narrowBits (r : ℕ) := (smallRate*256) * r^2

theorem narrow_bound {r W : ℕ} (hr : 0 < r) (hw : W ≤ r * Passive.eighth r) :
    smallRate * (Passive.eighth r)^7 * W ≤ narrowBits r := by
  calc
    _ ≤ smallRate * (Passive.eighth r)^7 * (r * Passive.eighth r) := Nat.mul_le_mul_left _ hw
    _ = smallRate * r * (Passive.eighth r)^8 := by ring
    _ ≤ smallRate * r * (256*r) := Nat.mul_le_mul_left _ (eighth_bounds hr).2
    _ = narrowBits r := by unfold narrowBits; ring

theorem SmallService.enumerated {cap : α → ℕ}
    (hc : Num Γ cap)
    (hi : ∀ i, 2^(smallRate * (Passive.eighth (r i))^7 * W i) ≤ cap i) :
    SmallService Γ r W u := by
  intro β Δ e inc v x p m R hr h _ hz f _
  exact f.data.explicit (hc.weaken inc) fun i =>
    (((x i).view (hr i) (h i).faithful).product_bound (hz i)).trans (hi (e i))

theorem SmallService.narrow {cap : α → ℕ} (hc : Num Γ cap)
    (hi : ∀ i, 2^narrowBits (r i) ≤ cap i)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, W i ≤ r i * Passive.eighth (r i)) :
    SmallService Γ r W u :=
  SmallService.enumerated hc fun i =>
    (Nat.pow_le_pow_right (by decide) (narrow_bound (hr i) (hw i))).trans (hi i)

end Node

end GI.LogSquared.FrameRAM
end
