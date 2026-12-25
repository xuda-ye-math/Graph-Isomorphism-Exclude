module

public import Isomorphism.LogSquared.FrameRAM.DifferenceBasis
public import Isomorphism.LogSquared.FrameRAM.BandActions
public import Isomorphism.LogSquared.FrameRAM.RelationCut

@[expose] public section

/-! # Generate the relations, the two projections and a section -/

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

theorem low : Map Γ (fun i => (d i).base) (fun i => (d i).low)
    (fun i => Data.toLow (M := M i)) :=
  FactorSpace.projection h.base _ (fun i => (d i).spans) h.rows

theorem evaluation (x : ∀ i, (M i).W) (hx : Word Γ (fun i => vector (d i).base (x i))) :
    Map Γ (fun i => (d i).algebra) (fun i => (d i).base)
      (fun i => Data.evaluate (M := M i) (x i)) :=
  ⟨h.algebra,h.base,h.cyclic x hx⟩

variable (hx : Word Γ (fun i => vector (d i).base (M i).point))
include hx

theorem relations : Word Γ (fun i => matrix (d i).algebra (d i).relations) :=
  (h.evaluation _ hx).fiber _ h.rows

theorem contactRows : Word Γ (fun i => matrix (d i).base (d i).contactRows) :=
  (Map.identity h.base).slice _ h.rows _ (h.cyclic _ hx)

theorem high : Map Γ (W := fun i => Data.High (M i))
    (fun i => (d i).base) (fun i => (d i).highBasis) (fun i => Data.toHigh (M := M i)) :=
  FactorSpace.projection h.base _ (fun i => (d i).contact_span) (h.contactRows hx)

theorem sectionHigh : Map Γ (V := fun i => Data.High (M i))
    (fun i => (d i).highBasis) (fun i => (d i).base) (fun i => (d i).raiseHigh) :=
  FactorSpace.embedding h.base _ (fun i => (d i).contact_span) (h.contactRows hx)

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
