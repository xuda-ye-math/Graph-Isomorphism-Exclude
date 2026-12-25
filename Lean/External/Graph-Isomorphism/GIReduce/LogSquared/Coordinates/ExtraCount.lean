module

public import GIReduce.LogSquared.Coordinates.RowAxes

@[expose] public section

/-! # Transport of a fourth-power table preserves its precise radix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)

def localCount (i : C.activeSlots) :=
  if h : refineSlot C i = true then (selectedLines C i c main h).val.length else 1

private theorem lineCount {E V : Type} [Field E] [AddCommGroup V] [Module E V] [DecidableEq E]
    (A : Option (LineTable E V)) (ne : Nonempty (choice A).I) :
    (lineDigit A ne).count = (A.map fun t => t.forms.length).getD 1 := by
  cases A <;> rfl

theorem extraCount (i : C.activeSlots) :
    (extra C c main i).count = localCount C c main ((orbits C).embed ((orbits C).kind i)) := by
  let _ := C.fieldEquality
  let O := orbits C
  let j := O.kind i
  let B := representatives C O c main
  unfold extra
  rw [lineCount]
  change ((B.atKind i j rfl).map fun t => t.forms.length).getD 1 =
    localCount C c main (O.embed j)
  unfold Representatives.atKind localCount
  by_cases h : useLines C O j
  · rw [dite_eq_left h,dite_eq_left (show refineSlot C (O.embed j) = true from h)]
    simp only [Option.map_some,Option.getD_some,LineTable.copy,LineTable.along_length,
      LineTable.refined,LineTable.ofDual,List.length_map]
    rfl
  · rw [dite_eq_right h,dite_eq_right (show ¬refineSlot C (O.embed j) = true from h)]
    rfl

end Physical

end GI.LogSquared.Coordinates.Native
end
