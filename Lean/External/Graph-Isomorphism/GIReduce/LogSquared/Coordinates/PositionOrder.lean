module

public import GIReduce.LogSquared.Coordinates.OrderedLetters
public import GIReduce.LogSquared.Coordinates.ChartNumber
public import GIReduce.LogSquared.Coordinates.RowChart

@[expose] public section

/-! # A common position order for chart numbering and the lifted presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models



variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


abbrev rawPositions : List (R.Rows c main O) :=
  (R.blockList c main O).map Sum.inl ++ R.marks.map Sum.inr

def positionOrder : ChartOrder (R.Rows c main O) where
  positions := (R.rawPositions c main O).dedup
  distinct := List.nodup_dedup _
  complete x := by
    apply List.mem_dedup.mpr
    cases x with
    | inl b => exact List.mem_append_left _ (List.mem_map_of_mem (R.listed c main O b))
    | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (R.marked i))

end Row

end GI.LogSquared.Coordinates.Native
end
