module

public import Isomorphism.LogSquared.FrameRAM.DifferenceRead

@[expose] public section

/-! # Read the target in the difference basis after translating by the slice representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

attribute [local instance] Data.highTower
namespace Visible
variable (h : Visible Γ d)
include h
variable (hx : Word Γ (fun i => vector (d i).base (M i).point))
include hx

variable {c : ∀ i, GeneratorCoset (G i)} (hc : ∀ i, Data.matched (M i) (c i))

theorem shift (hy : Word Γ (fun i => vector (d i).base (Data.shiftedPoint (M := M i) (c i)))) :
    Word Γ (fun i => vector (d i).deltaBasis (Data.shift (c i) (hc i))) := by
  have a := h.choose _ _ hy (h.low.apply _ hx)
  have u := h.mul (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ _ _ a hy
  apply (h.delta hx).back (fun i => Data.entry_injective) _
  apply (Elimination.sub_row h.base.prime ((h.high hx).apply _ u) ((h.high hx).apply _ hx)).congr
  intro i
  exact congrArg (vector (d i).highBasis) ((d i).shift_eq (c i) (hc i)).symm

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
