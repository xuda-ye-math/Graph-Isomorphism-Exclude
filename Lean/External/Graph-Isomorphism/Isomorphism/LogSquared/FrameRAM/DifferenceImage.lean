module

public import Isomorphism.LogSquared.FrameRAM.DifferenceRead

@[expose] public section

/-! # Read the linear part and the translation of a lifted element -/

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

theorem transport (z : ∀ i, Data.High (M i))
    (hz : Word Γ (fun i => vector (d i).highBasis (z i))) :
    Word Γ (fun i => vector (d i).highBasis
      ((Data.lifts (c i) (hc i)).high (g i) ((d i).pre (g i).val • z i))) := by
  have a := h.scalarHigh hx _ z (h.pre hx _ act) hz
  apply ((h.high hx).apply _ (act.apply _ ((h.sectionHigh hx).apply _ a))).congr
  intro i
  exact congrArg (vector (d i).highBasis) ((d i).high_eq (c i) (hc i) (g i) _).symm

theorem linear (f : ∀ i, Data.Delta (M i))
    (hf : Word Γ (fun i => vector (d i).deltaBasis (f i))) :
    Word Γ (fun i => vector (d i).deltaBasis
      ((Data.lifts (c i) (hc i)).linear.act (g i) (f i))) := by
  apply (h.delta hx).back (fun i => Data.entry_injective) _
  apply (h.transport hx hc g act _ ((h.delta hx).apply f hf)).congr
  intro i
  exact congrArg (vector (d i).highBasis) ((d i).image_eq (c i) (hc i) (g i) (f i)).symm

theorem translation :
    Word Γ (fun i => vector (d i).deltaBasis
      ((Data.lifts (c i) (hc i)).delta Data.start (g i))) := by
  have v := (h.high hx).apply _ hx
  apply (h.delta hx).back (fun i => Data.entry_injective) _
  apply (Elimination.sub_row h.base.prime (h.transport hx hc g act _ v) v).congr
  intro i
  exact congrArg (vector (d i).highBasis) ((d i).delta_eq (c i) (hc i) (g i)).symm

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
