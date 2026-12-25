module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreFinish
public import Isomorphism.LogSquared.CoordinateRAM.PointBranchPlan

@[expose] public section

/-! # The actual subgroup, kernel and transversal used by a point correction -/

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

abbrev sectionMap := namedMap a.D a.upper.subtype

omit [Fintype a.I] in
theorem section_injective : Function.Injective (sectionMap a) :=
  a.upper.subtype_injective.comp a.fixedGroup.subtype_injective

abbrev points := subDomain a.D (sectionMap a) z (section_injective a)

abbrev selected := pick a.D (sectionMap a) (named a.D a.upper.subtype)
  z (section_injective a) h main

abbrev kernelRows := joinList a.D (sectionMap a) (named a.D a.upper.subtype)
  z (section_injective a) r

abbrev tails := (selected a h main z).reps (points a z).ρ (points a z).points
  (points a z).faithful (points a z).covers (internal z.generators) (kernelRows a (r := r) z)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
