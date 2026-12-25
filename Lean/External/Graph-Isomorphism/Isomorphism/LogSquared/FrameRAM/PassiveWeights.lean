module

public import Isomorphism.LogSquared.FrameRAM.PassiveEight
public import Isomorphism.LogSquared.FrameRAM.Amount

@[expose] public section

/-! # The first passive cutoff is computed from the displayed positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

open DualAxis
namespace PassiveView

variable {r W k cap : α → ℕ} {b : ∀ i, PassiveView (a i) (r i) (W i)}
    (m : ∀ i, (b i).Chart)

abbrev inputs := fun i => (m i).node

theorem limit {l : ∀ i, List (m i).node.v.P.I}
    (d : Weights Γ (inputs m) l) (hr : Num Γ r) (hw : Num Γ W) :
    Num Γ (fun i => (m i).node.z.M) := by
  have R := readTerminalRadius hr hw
  have t := readEighth R
  exact Meter.threshold d.amount (R.mul (t.add (Num.const _ 1)))
    (((Num.const _ smallRate).mul (Cap.fixed_power t 7)).mul R)

theorem install {l : ∀ i, List (m i).node.v.P.I}
    (z : Data Γ (inputs m)) (d : Weights Γ (inputs m) l) (hr : Num Γ r) (hw : Num Γ W)
    (space : Num Γ cap) (fits : ∀ i, 2^(W i + (r i)^2) ≤ cap i)
    (hs : ∀ i, k i ≤ 2^r i) (bound : ∀ i, W i ≤ k i * r i) :
    Entry Γ (inputs m) l := by
  have u := limit m d hr hw
  refine ⟨z,d,u,GI.RAM.First.Quartic.Terminal.twoPow u
    (Cap.fixed_power space passiveRate) ?_⟩
  intro i
  have cost := (b i).scan (hs i) (bound i)
  have low : (m i).node.z.M ≤ scanBits (b i).family.limits := by
    change (b i).family.limits.M ≤ _
    unfold scanBits
    omega
  refine (Nat.pow_le_pow_right (by decide) (low.trans cost)).trans ?_
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (fits i) _

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
