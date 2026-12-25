module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorLift

@[expose] public section

/-! # Read the sizes from marked sites in a selected branch -/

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

set_option maxHeartbeats 600000 in
theorem sizes (s : Selected Γ b) (read : NaturalCounts Γ b) : PointBoard.SizeAt Γ (fun i => (b i).board) := by
  intro j hj
  have p : Num Γ (fun i => ((b i).spot (j i)).val) := hj.congr (fun _ => rfl)
  with_reducible_and_instances exact readSize s read j p

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
