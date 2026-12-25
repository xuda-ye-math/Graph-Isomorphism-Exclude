module

public import Isomorphism.LogSquared.LeafRAM.Labels

@[expose] public section

/-! # Framed extension-field coefficients in the fixed fourth-power basis -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

theorem fieldAt {X : α → Type} {l : ∀ b, List (X b)} (f : ∀ b, X b → Bits)
    (hw : Word Γ (fun b => fields ((l b).map (f b)))) {r : ∀ b, X b}
    (hr : Spectral.At Γ l r) : Word Γ (fun b => f b (r b)) := by
  obtain ⟨j,hj,eq⟩ := hr
  refine (Fields.indexed (l := fun b => (l b).map (f b)) hw hj (fun b => ?_)).congr ?_
  · rw [List.length_map]
    exact (j b).isLt
  intro b
  rw [List.getElem_map,← eq b]
  rfl

def ambient (z : ChiefJob) (v : z.N.Fourth) :=
  fields (z.N.fourthRows.map (fun r =>
    Elimination.row (Coordinates.fromBasis z.D.scalarBasis).tests
      (z.N.ambientFourthBasis.repr v r)))

theorem ambient_read {y : α → ChiefJob} (z : ∀ b, (y b).N.Fourth)
    (hw : Word Γ (fun b => ambient (y b) (z b))) :
    GI.RAM.Quartic.Columns.Vector Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientFourthBasis) (fun b => (y b).N.fourthRows) z := by
  intro β Δ e inc r hr
  have h₀ := Word.weaken hw inc
  exact fieldAt (l := fun w => (y (e w)).N.fourthRows)
    (fun w j => Elimination.row (Coordinates.fromBasis (y (e w)).D.scalarBasis).tests
      ((y (e w)).N.ambientFourthBasis.repr (z (e w)) j)) h₀ hr

theorem projection {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (v : ∀ b, (y b).N.Fourth) (hv : Word Γ (fun b => ambient (y b) (v b))) :
    Word Γ (fun b => SampleChart.encode (y b) (i b)
      ((rowProjection (y b) (i b)).q (v b))) := by
  obtain ⟨s,t⟩ := readProjectors y h i hi
  exact (SampleChart.measured h i s t).encode
    (v := fun b => (rowProjection (y b) (i b)).q (v b))
    (GI.RAM.Quartic.Columns.projection (fun b => (s b).columns)
      (h.data.scalarBasis (fun b => (y b).D)) (layers h).fourthLength
      (fun b => (y b).N.fourthRows_spec) t (z := v) (ambient_read v hv))

end GI.LogSquared.Wide.Wire.LeafPlay
end
