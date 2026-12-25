module

public import Isomorphism.LogSquared.FrameRAM.MeteredRounds

@[expose] public section

/-! # Discharge all eight tree transitions on the first numbered passive chart -/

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
open GI.LogSquared.Positions DualAxis Summand.Assembly
namespace PassiveView

theorem Chart.initialMeter {v : Node} {r W k : ℕ} {p : PassiveView v r W}
    (m : p.Chart) (hs : k ≤ 2^r) (hw : W ≤ k*r) :
    Meter (Passive.eighth (terminalRadius r W)) p.family.widthSum (W+r^2) 0
      (terminalRadius r W) m.node.profile := by
  refine ⟨m.beginRound hs hw,rfl,?_⟩
  rw [pow_zero,one_mul]
  exact eighth_spec _

variable {a : α → Node} {r W k b : α → ℕ} {p : ∀ i, PassiveView (a i) (r i) (W i)}
    (m : ∀ i, (p i).Chart)

theorem compareAll (main : CFSG) (c : CoverFacts) (facts : PolarFacts)
    (service : PrimaryService) (run : Traversal)
    (hr : Num Γ r) (hw : Num Γ W) (lease : Num Γ b)
    (pay : ∀ i, 2^(W i+(r i)^2) ≤ b i)
    (hs : ∀ i, k i ≤ 2^r i) (bound : ∀ i, W i ≤ k i * r i)
    (h : Equipped Γ (inputs m)) : Solved Γ (inputs m) := by
  let D := fun i => W i + (r i)^2
  let w := fun i => (p i).family.widthSum
  have price : ∀ i, w i ≤ D i := fun i => (p i).bound.trans (Nat.le_add_right _ _)
  have radius := readTerminalRadius hr hw
  have base := metered main c facts service run (readEighth radius) lease pay price
    8 0 rfl (by decide) _ radius
  have g := fun i => (m i).initialMeter (hs i) (bound i)
  refine run base (inputs m) g h (scales m hr hw lease pay hs bound) ?_
  refine fund (j := 0) (t := roundsFor r W) (W := w) (r := fun i => terminalRadius (r i) (W i))
    1 g ?_ h lease pay
  intro i
  rw [one_mul]
  exact price i

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
