module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRatio
public import GIReduce.LogSquared.Positions.ChartMain

@[expose] public section

/-! # Use the ambient heavy-name stabilizer for trial-group comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable (a : PointBoard) (z : GeneratorCoset a.fixedGroup)

def inMain : branch z →* Main a.D :=
  (inclusion a z).codRestrict (Main a.D) fun g => Subgroup.mem_iInf.mpr (tags a z g)

theorem inMain_vector (v : (regular a z).Vectors) (g : branch z) :
    inMain a z g ∈ (globalHeavy a.D).atVector v ↔ g ∈ (regular a z).atVector v :=
  Iff.rfl

theorem inMain_form (v : (regular a z).Forms) (g : branch z) :
    inMain a z g ∈ (globalHeavy a.D).atForm v ↔ g ∈ (regular a z).atForm v :=
  Iff.rfl

theorem inMain_perm (g : branch z) :
    a.fullAction (inMain a z g).val = act a.stabilizerAction z g :=
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
