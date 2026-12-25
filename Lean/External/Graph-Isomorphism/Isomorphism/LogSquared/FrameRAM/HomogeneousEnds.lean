module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousMove

@[expose] public section

/-! # Both distinguished vectors of the scalar transport problem -/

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

open LinearizationRAM

theorem originWord :
    Word Γ (fun i => vector (Homogeneous.joined (d i).deltaBasis)
      ((0,1) : Data.Delta (M i) × ZMod (p i))) := by
  exact Product.pair (Elimination.zero_row _ (h.delta hx).source.width)
    (Homogeneous.ground h.base.prime).one

theorem shiftWord (hy : Word Γ (fun i => vector (d i).base (Data.shiftedPoint (M := M i) (c i)))) :
    Word Γ (fun i => vector (Homogeneous.joined (d i).deltaBasis)
      (Data.shift (c i) (hc i),(1 : ZMod (p i)))) := by
  exact Product.pair (h.shift hx hc hy) (Homogeneous.ground h.base.prime).one

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
