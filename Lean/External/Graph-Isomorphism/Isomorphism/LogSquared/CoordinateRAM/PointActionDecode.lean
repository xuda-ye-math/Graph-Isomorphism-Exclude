module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLocal

@[expose] public section

/-! # Decode the outer motion in both directions and read projected entries without a preimage -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
open GI.Tables
open RosterRead

structure AmbientData (Γ : Formula.Context α) (x : α → PointBoard)
    (g : ∀ i, (x i).A.ambient) : Prop where
  forward : ∀ z : ∀ i, (x i).X, Known Γ x z →
    Known Γ x (fun i => (g i).val.outer (z i))
  backward : ∀ z : ∀ i, (x i).X, Known Γ x z →
    Known Γ x (fun i => (g i).val.outer⁻¹ (z i))
  entry : ∀ z : ∀ i, (x i).X, Known Γ x z →
    ∃ j : ∀ i, Fin ((x i).locals (z i)).length, Num Γ (fun i => (j i).val) ∧
      ∀ i, (g i).val.base (z i) = (((x i).locals (z i)).get (j i)).val

theorem CoverTests.backwardAt (h : CoverTests Γ x)
    (g : ∀ i, (x i).D.lifted.ambient) (hg : Scan.Table Γ (fun i => (x i).fullAction (g i)))
    (z : ∀ i, (x i).X) (hz : Known Γ x z) :
    Known Γ x (fun i => (g i).val.outer⁻¹ (z i)) := by
  apply (h.baseRead g hg z hz).site.congr
  intro i
  dsimp only
  rw [((x i).baseEffect (g i) (z i)).1,axis_rank]

theorem CoverTests.decode (h : CoverTests Γ x)
    (g : ∀ i, (x i).D.lifted.ambient) (hg : Scan.Table Γ (fun i => (x i).fullAction (g i))) :
    AmbientData Γ x (fun i => (x i).D.projection (g i)) := by
  refine ⟨?_,h.backwardAt g hg,?_⟩
  · intro z hz
    have hn : Scan.Table Γ (fun i => (x i).fullAction (g i)⁻¹) :=
      Word.congr (hg.inv h.total) fun i => by dsimp only; rw [map_inv]
    apply (h.backwardAt _ hn z hz).congr
    intro i
    change ((x i).numberAt (((g i).val.outer⁻¹)⁻¹ (z i))).val =
      ((x i).numberAt ((g i).val.outer (z i))).val
    rw [inv_inv]
  · intro z hz
    exact ⟨fun i => (x i).baseIndex (g i) (z i),(h.baseRead g hg z hz).row,
      fun i => (x i).projectedBase (g i) (z i)⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
