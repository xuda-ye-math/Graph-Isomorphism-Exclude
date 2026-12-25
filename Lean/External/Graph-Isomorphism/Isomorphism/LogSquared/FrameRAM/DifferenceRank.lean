module

public import Isomorphism.LogSquared.FrameRAM.DifferenceRows

@[expose] public section

/-! # The effective evaluation basis has exactly the required dimension -/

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
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)


theorem height : d.packed.1 = Sections.height (ZMod p) (factor M) := by
  rw [Sections.height,finrank_eq_card_basis d.deltaBasis,Fintype.card_fin]

theorem columns_delta :
    columns d.packed.2 d.highBasis (entry (M := M)).range.subtype =
      columns d.deltaBasis d.highBasis (entry (M := M)) := by
  rw [columns_eq,columns_eq]
  exact congrArg (matrix d.highBasis)
    (List.map_congr_left fun j _ => (d.entry_delta j).symm)

end Data
end Bands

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

theorem delta : Map Γ (V := fun i => Data.Delta (M i)) (W := fun i => Data.High (M i))
    (fun i => (d i).deltaBasis) (fun i => (d i).highBasis)
    (fun i => Data.entry (M := M i)) := by
  have e := (h.high hx).target.embedded _ _ (fun i => (d i).range_span) (h.rangeRows hx)
  exact ⟨⟨h.base.prime,e.source.size⟩,e.target,e.images.congr fun i => (d i).columns_delta⟩

theorem height : Num Γ (fun i => Sections.height (ZMod (p i)) (Data.factor (M i))) :=
  (h.delta hx).source.size.congr fun i => (d i).height

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
