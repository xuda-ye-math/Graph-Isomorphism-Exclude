module

public import Isomorphism.LogSquared.FrameRAM.FramePrice
public import Isomorphism.LogSquared.FrameRAM.FrameDigits
public import Isomorphism.LogSquared.FrameRAM.PassiveEndgame

@[expose] public section

/-! # The original radius and width pay for scanning the accumulated passive positions -/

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
variable {r W : α → ℕ}

theorem readTerminalRadius (hr : Num Γ r) (hw : Num Γ W) :
    Num Γ (fun i => terminalRadius (r i) (W i)) := by
  have e := Cap.log_num (hw.add (Num.const _ 2))
  apply (hr.iteLe e e hr).congr
  intro i
  exact (max_def ..).symm

def passiveRate := (2*firstScanRate smallRate + letterRate)*9

theorem PassiveView.scan {v : Node} {r W s : ℕ} (b : PassiveView v r W)
    (hs : s ≤ 2^r) (hw : W ≤ s*r) :
    scanBits b.family.limits ≤ passiveRate*(W+r^2) := by
  apply (first_cost b.family b.job).trans
  rw [passiveRate,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_add]
  exact Nat.add_le_add (b.bound.trans (Nat.le_mul_of_pos_left _ (by decide)))
    (terminal_square b.pos hs hw)

theorem PassiveView.scales {s cap : α → ℕ}
    {b : ∀ i, PassiveView (a i) (r i) (W i)} (m : ∀ i, (b i).Chart)
    (hr : Num Γ r) (hw : Num Γ W) (hn : Num Γ cap)
    (pay : ∀ i, 2^(W i + (r i)^2) ≤ cap i)
    (hs : ∀ i, s i ≤ 2^r i) (fit : ∀ i, W i ≤ s i * r i) :
    Scale Γ (fun i => (m i).node) :=
  Scale.of_rate passiveRate (readEighth (readTerminalRadius hr hw)) hn pay
    (fun i => (b i).scan (hs i) (fit i))

end Node

end GI.LogSquared.FrameRAM
end
