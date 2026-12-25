module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreSolvable
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreFold

@[expose] public section

/-! # Expose the actual support and reciprocal-frame schedule on a trial -/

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
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I] {r : ℕ}
    (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (z : GeneratorCoset a.fixedGroup)

attribute [local instance] vectorEq heavyVectors formEq forms
open GI.LogSquared.Positions.Mixed (limit level)

abbrev tags := still a.D (sectionMap a) (named a.D a.upper.subtype) z
abbrev regular := GI.LogSquared.Positions.Mixed.Chart.heavy a.D (inclusion a z) (tags a z)
abbrev lightMap := light a.D (inclusion a z)
abbrev menu (width : ℕ) :=
  GI.LogSquared.Positions.Mixed.schedule (regular a z) (lightOrder a.D)
    (roster a.D (inclusion a z) (tags a z)) width (level a.u)

abbrev Input := Finset (Light a.A a.w a.u) × (regular a z).Frame

abbrev test (p : Input a z) :=
  GI.LogSquared.Positions.Mixed.cut (regular a z) (lightMap a z) p

abbrev filtered (p : Input a z) :=
  GI.LogSquared.Positions.Mixed.cutList (regular a z) (points a z) (anchor a.D)
    (lightOrder a.D) (internal z.generators) (roster a.D (inclusion a z) (tags a z)) p

theorem test_correct (p : Input a z) :
    listGroup (filtered a z p) = test a z p :=
  GI.LogSquared.Positions.Mixed.cutList_eq (regular a z) (lightMap a z) (points a z)
    (anchor a.D) (anchor_eq a.D (inclusion a z) (mono a z)) (lightOrder a.D)
    (suborder_full a.D _) (internal z.generators) (internal_generated _)
    (roster a.D (inclusion a z) (tags a z)) p

abbrev piece (p : Input a z) :=
  GI.LogSquared.Positions.Terminal.derive (points a z) (test a z p)
    (filtered a z p) (test_correct a z p)

theorem merge_eq (width : ℕ) :
    GI.LogSquared.Positions.Terminal.merge (points a z) (piece a z) (menu a z width) =
      kernelRows a (r := width) z := rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
