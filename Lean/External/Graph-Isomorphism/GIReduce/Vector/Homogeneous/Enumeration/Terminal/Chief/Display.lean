module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Relative
public import GIReduce.Bound.Enumeration.Ordinary.Cells

@[expose] public section

/-!
# Displaying the mixed model in ambient-column coordinates

The quotient basis scans the original fourth-power basis. Its selection
depends only on the images of the columns. An arbitrary linear section
in the split-column record is used to prove separation. It contributes
no input to the installed computation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

open Decompose.Effective GI.Enumeration

variable (z : C.AtomRow)

def columns :
    SplitColumns N.powerBase.K N.Fourth (z.family.W z.label) (Four N.ambientIndex) where
  basis := N.ambientFourthBasis
  order := N.fourthRows
  full := N.fourthRows_spec.full
  q := (z.family.q z.label).comp N.fourthExtension.toLinearMap
  inc := N.fourthExtension.symm.toLinearMap.comp (z.family.lift z.label)
  same w := by
    change z.family.q z.label (N.fourthExtension
      (N.fourthExtension.symm (z.family.lift z.label w))) = w
    rw [LinearEquiv.apply_symm_apply]
    exact z.family.lift_eq z.label w

def display : Coordinate.WideLabel z.action C.sourceWeight :=
  z.wide.inBasis z.columns.quotientBasis

theorem display_respects : z.display.Respects := z.respects

abbrev gens := z.scheme.labelGens (C.joint_count z.main) z.row

theorem generated : listGroup z.gens = ⊤ :=
  z.scheme.labelGens_top (C.joint_count z.main) z.row

variable (hd : 5 ≤ d) (x : N.VectorPair)

def entry : (C.jointChart z.main).Local x z.row (cellLimit 1 d N.dimension) :=
  letI := C.fieldEquality
  z.display.installed C.scalarBasis hd z.display_respects z.gens z.generated x
    (by rw [cellLimit,pow_one]; exact Nat.mul_pos (work_pos d) (Nat.succ_pos _))

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
