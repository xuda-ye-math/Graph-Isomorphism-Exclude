module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorRow

@[expose] public section

/-! # Recover the uncompressed source slot from the atlas position number -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.Position.Equalizer GI.Position.Batches.Mixed
open GI.RAM.Quartic

theorem activeSource (s : Selected Γ b) (j : ∀ i, (b i).HeavySite)
    (hj : Num Γ (fun i => ((b i).spot (j i)).val)) :
    Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).sourceAt (j i)) := by
  obtain ⟨q,hq,he⟩ := (s.read (fun i => (b i).spot (j i)) hj).slot
  refine ⟨q,hq,fun i => (he i).trans ?_⟩
  exact congrArg (b i).z.origin ((b i).spot_eq (j i))

def NaturalCounts (Γ : Formula.Context α) (b : α → Branch) :=
  ∀ x : ∀ i, (b i).z.C.activeSlots, Spectral.At Γ (fun i => (b i).z.slots) x →
    (∀ i, ¬compress (b i).z.C (x i)) →
    Num Γ (fun i => selectedVectors (b i).z.C ((b i).z.O.embed ((b i).z.O.kind (x i))))

theorem readSize (s : Selected Γ b) (read : NaturalCounts Γ b) (j : ∀ i, (b i).HeavySite)
    (hj : Num Γ (fun i => ((b i).spot (j i)).val)) :
    Num Γ (fun i => (b i).board.heavySize (j i)) :=
  (read _ (activeSource s j hj) (fun i => ((b i).isMarked (j i)).2.1)).congr
    (fun i => ((b i).site_count (j i)).symm)

open GI.LogSquared.Positions.Mixed.Chart

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
