module

public import Isomorphism.LogSquared.CoordinateRAM.PointFlags
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-! # Concatenate the filtered block stream and the letter stream -/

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

structure Input where
  p : ℕ
  d : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finiteP : Fintype P]
  [eqP : DecidableEq P]
  N : Frame.{0,0} p P d
  [nontrivialV : Nontrivial N.V]
  C : N.Chief
  R : Row C
  c : CoverFacts
  main : GI.CFSG
  O : SlotOrbit C.activePerm

namespace Input
attribute [instance] prime finiteP eqP nontrivialV

variable (z : Input)

abbrev block := z.R.blockAt z.c z.main z.O
abbrev rawBlocks := z.R.blockList z.c z.main z.O
abbrev start := blockCode z.R z.c z.main z.O
abbrev lettersAt := z.R.markedAt
abbrev code := positionCode z.R z.c z.main z.O
abbrev sites := (z.R.positionOrder z.c z.main z.O).positions
abbrev slots := z.C.activeRows

end Input

variable {z : α → Input}

def Blocks (Γ : Formula.Context α) (z : α → Input) :=
  Archive.Visible Γ (fun i => (z i).start) (fun i => (z i).rawBlocks)

def Letters (Γ : Formula.Context α) (z : α → Input) :=
  Archive.Visible Γ (fun i => markCode (z i).R) (fun i => (z i).R.marks)

def Positions (Γ : Formula.Context α) (z : α → Input) :=
  Archive.Visible Γ (fun i => (z i).code) (fun i => (z i).sites)

theorem join (b : Blocks Γ z) (l : Letters Γ z) : Positions Γ z := by
  apply (Archive.Records.append b l).congr
  exact fun i => (label_order (z i).R (z i).c (z i).main (z i).O).symm

theorem blocks (hn : Num Γ (fun i => (z i).slots.length))
    (test : Num (Γ.bindFin fun i => (z i).slots.length)
      (fun j => bit (((z j.1).block ((z j.1).slots.get j.2)).isSome = true))) :
    Blocks Γ z := by
  apply selectedList (fun i => (z i).slots) (fun i => (z i).block) (fun i => (z i).start)
    (fun _ j => label j.val 0) hn _ test (fun _ => block_code _ _ _ _)
  exact (Num.finIndex Γ _).put.append (Word.const _ (Codec.nat.put 0 ++ []))

theorem letters (hn : Num Γ (fun i => (z i).slots.length))
    (bands : Archive.Visible (Γ.bindFin fun i => (z i).slots.length)
      (fun j => markCode (z j.1).R)
      (fun j => (z j.1).lettersAt ((z j.1).slots.get j.2))) :
    Letters Γ z :=
  Archive.flatMap (f := fun i => markCode (z i).R) (fun i => (z i).slots)
    (fun i => (z i).lettersAt) hn bands

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
