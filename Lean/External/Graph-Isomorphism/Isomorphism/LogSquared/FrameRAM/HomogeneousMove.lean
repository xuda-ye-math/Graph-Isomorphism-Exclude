module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousBasis
public import Isomorphism.LogSquared.FrameRAM.HomogeneousAdd
public import Isomorphism.LogSquared.FrameRAM.DifferenceImage

@[expose] public section

/-! # Evaluate the homogeneous action in the computed product basis -/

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

variable (g : ∀ i, Tail.group (c i))
    (act : Map Γ (fun i => (d i).base) (fun i => (d i).base)
      (fun i => ((M i).action.act (g i).val).toLinearMap))
include act

open LinearizationRAM
theorem homogeneous (v : ∀ i, Data.Delta (M i) × ZMod (p i))
    (hv : Word Γ (fun i => vector (Homogeneous.joined (d i).deltaBasis) (v i))) :
    Word Γ (fun i => vector (Homogeneous.joined (d i).deltaBasis)
      (((Data.lifts (c i) (hc i)).homogeneous Data.start).act (g i) (v i))) := by
  have b := (h.delta hx).source
  obtain ⟨u,r⟩ := LinearizationRAM.Product.split (b := fun i => Double.Base.prime (p i)) b (v := v) hv
  exact LinearizationRAM.Product.pair (Homogeneous.add b (h.linear hx hc g act _ u)
    (h.translation hx hc g act) r) r

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
