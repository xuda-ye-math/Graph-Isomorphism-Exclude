module

public import Isomorphism.LogSquared.FrameRAM.PassiveWeights

@[expose] public section

/-! # Solve every fixed-rank eight-round instance from the shared product-change procedure -/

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

open GI.LogSquared.Models

abbrev roundsFor (r W : α → ℕ) := fun i => Passive.eighth (terminalRadius (r i) (W i))

theorem compare {n : ℕ} (main : CFSG) (c : CoverFacts) (f : PolarFacts)
    (hr : Num Γ r) (hw : Num Γ W)
    (space : Num Γ cap) (fits : ∀ i, 2^(W i + (r i)^2) ≤ cap i)
    (hs : ∀ i, k i ≤ 2^r i) (bound : ∀ i, W i ≤ k i * r i)
    (build : Rebuild Γ (roundsFor r W) (fun i => (b i).family.widthSum)
      (fun i => W i + (r i)^2) n)
    (h : Equipped Γ (inputs m)) (rank : ∀ i, (m i).node.v.P.rank ≤ n) :
    Solved Γ (inputs m) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have t : Num Γ (roundsFor r W) := readEighth (readTerminalRadius hr hw)
  have base := rounds main c f t space fits
    (fun i => (b i).bound.trans (Nat.le_add_right _ _)) build 8 0 rfl (by decide)
  exact atScale main base n inc (inputs m)
    (fun i => (m i).beginRound (hs i) (bound i)) h
    (scales m hr hw space fits hs bound) rank

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
