module

public import Isomorphism.LogSquared.FrameRAM.DifferenceMaps

@[expose] public section

/-! # Compute the exact evaluation image, including the zero space -/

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

theorem scalarHigh (a : ∀ i, A i) (v : ∀ i, Data.High (M i))
    (ha : Word Γ (fun i => vector (d i).algebra (a i)))
    (hv : Word Γ (fun i => vector (d i).highBasis (v i))) :
    Word Γ (fun i => vector (d i).highBasis (a i • v i)) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have w := h.mul inc a (fun i => (d i).raiseHigh (v i)) ha ((h.sectionHigh hx).apply v hv)
  apply ((h.high hx).apply _ w).congr
  intro i
  apply congrArg (vector (d i).highBasis)
  change (Data.contact (M i)).mkQ (a i • (d i).raiseHigh (v i)) = _
  rw [map_smul]
  exact congrArg (fun z : Data.High (M i) => a i • z) (GI.Auxiliary.Radical.Space.right
    (d i).base (d i).contactRows (d i).contact_span (v i))

theorem rangeRows : Word Γ (fun i => matrix (d i).highBasis (d i).rangeRows) := by
  refine Relations.compute (A := A) (W := fun i => Data.High (M i))
    (l := fun i => (d i).relations) (s := fun i => (d i).candidates)
    h.algebra (h.high hx).target (h.relations hx) ((h.high hx).pushRows _ h.rows) ?_
  intro β Δ e inc
  exact (h.pull inc).scalarHigh (hx.weaken inc)

end Visible
end Bands

end GI.LogSquared.FrameRAM
end
