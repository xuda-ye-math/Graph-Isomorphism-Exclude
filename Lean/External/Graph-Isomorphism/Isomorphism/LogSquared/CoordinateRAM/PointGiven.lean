module

public import Isomorphism.LogSquared.CoordinateRAM.Sheet
public import GIReduce.LogSquared.Coordinates.RowGather

@[expose] public section

/-! # Two arbitrary vectors in a projected space

The line comparison operates on row coordinates. Pure fourth powers are
only one way to supply them. No spanning assertion about pure powers is
needed, including in small characteristic.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Coordinates
open GI.Vector.Affine.Frame.Coordinate GI.LogSquared.Coordinates.Native
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

abbrev LinePair (y : ChiefJob) (i : Index y) :=
  (family y).W (atRow y i) × (family y).W (atRow y i)

def sampled (y : ChiefJob) (i : Index y) (q : y.N.VectorPair) : LinePair y i :=
  (GenuineRow.sample (family y) (atRow y i) q.source,
    GenuineRow.sample (family y) (atRow y i) q.target)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
