module

public import Isomorphism.LogSquared.CoordinateRAM.PointFilter

@[expose] public section

/-! # Use the active slot number and the optional letter as the position address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical

def activeId (i : C.activeSlots) : Fin C.activeRows.length :=
  ⟨_,List.idxOf_lt_length_of_mem (C.activeRows_spec.full i)⟩

omit [Nontrivial N.V] in
theorem activeId_get (j : Fin C.activeRows.length) :
    activeId (C := C) (C.activeRows.get j) = j :=
  Fin.ext (List.get_idxOf C.activeRows_spec.nodup j)

omit [Nontrivial N.V] in
theorem get_activeId (i : C.activeSlots) : C.activeRows.get (activeId (C := C) i) = i :=
  List.idxOf_get (activeId (C := C) i).isLt

def label (j k : ℕ) := Codec.nat.put j ++ (Codec.nat.put k ++ [])

def blockCode (b : R.Blocks c main O) :=
  label (activeId (C := C) (R.underlying c main O b)).val 0

def markCode (z : R.Marked) := label (activeId (C := C) z.1.1.val).val (z.2.val.val+1)

def positionCode : R.Rows c main O → Bits := Sum.elim (blockCode R c main O) (markCode R)

theorem block_code (j : Fin C.activeRows.length) (b : R.Blocks c main O)
    (h : R.blockAt c main O (C.activeRows.get j) = some b) :
    blockCode R c main O b = label j.val 0 := by
  rw [blockCode,R.blockAt_value c main O _ b h,activeId_get]

theorem mark_code (i : R.Big) (x : letters C i.val (R.compressed i)) (z : R.Marked)
    (h : R.letterAt i x = some z) :
    markCode R z = label (activeId (C := C) i.val).val (x.val+1) := by
  obtain ⟨e,f⟩ := origin R i x z h
  rw [markCode,f,e]

theorem label_order :
    (R.positionOrder c main O).positions.map (positionCode R c main O) =
      (R.blockList c main O).map (blockCode R c main O) ++ R.marks.map (markCode R) := by
  rw [position_order,Row.rawPositions,List.map_append,List.map_map,List.map_map]
  rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
