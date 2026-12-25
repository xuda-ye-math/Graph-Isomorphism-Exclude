module

public import Isomorphism.LogSquared.CoordinateRAM.PointStream

@[expose] public section

/-! # Display the surviving numerical letters of one active slot -/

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
variable {z : α → Input}

abbrev Input.width (u : Input) (a : u.R.Big) :=
  let _ := u.C.factorEq a.val
  (sample u.C a.val (u.R.compressed a)).points.length

def Band (Γ : Formula.Context α) (z : α → Input) (a : ∀ i, (z i).C.activeSlots) :=
  Archive.Visible Γ (fun i => markCode (z i).R) (fun i => (z i).lettersAt (a i))

theorem largeBand (a : ∀ i, (z i).R.Big)
    (ha : Num Γ (fun i => (activeId (C := (z i).C) (a i).val).val))
    (hn : Num Γ (fun i => (z i).width (a i)))
    (test : Num (Γ.bindFin fun i => (z i).width (a i))
      (fun j => bit (accepted ((z j.1).R.labels (a j.1)) j.2))) :
    Band Γ z (fun i => (a i).val) := by
  let n := fun i => (z i).width (a i)
  let v := fun i (j : Fin (n i)) => label (activeId (C := (z i).C) (a i).val).val (j.val+1)
  have hv : Word (Γ.bindFin n) (fun j => v j.1 j.2) :=
    (ha.liftFin n).put.append ((((Num.finIndex Γ n).add (Num.const _ 1)).put).append
      (Word.const _ []))
  have e := selected (n := n) (fun i => (z i).R.letterAt (a i)) (fun i => markCode (z i).R)
    v hn hv (test.congr fun j => congrArg bit (propext
      (mark_flag (z j.1).R (a j.1) j.2).symm)) (fun i => mark_code (z i).R (a i))
  apply e.congr
  intro i
  unfold Input.lettersAt Row.markedAt
  dsimp only
  split
  · rfl
  · rename_i h
    exact (h (a i).property).elim

theorem band (a : ∀ i, (z i).C.activeSlots)
    (hl : Num Γ (fun i => bit ((z i).R.large (a i))))
    (yes : Band (Γ.reindex (@Subtype.val α (fun i => (z i).R.large (a i))))
      (fun i => z i.val) (fun i => a i.val)) : Band Γ z a := by
  apply cases_word hl
  · exact yes
  apply (Archive.none _ (id : Bits → Bits)).congr
  intro i
  unfold Input.lettersAt Row.markedAt
  dsimp only
  split
  · rename_i h
    exact (i.property h).elim
  · rfl

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
