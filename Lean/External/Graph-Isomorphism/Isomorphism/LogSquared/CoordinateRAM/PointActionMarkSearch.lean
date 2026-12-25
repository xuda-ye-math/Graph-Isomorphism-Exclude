module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrigin
public import Isomorphism.LogSquared.CoordinateRAM.PointCutShade

@[expose] public section

/-! # Find the board mark of a letter by its slot and positive tag -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape

namespace Input
variable (u : Input) (j : u.R.Big)

abbrev Letter := Native.letters u.C j.val (u.R.compressed j)

def matchesLetter (x : u.Letter j) (s : u.Row) : Bool :=
  decide (u.origin s = j.val ∧ u.tag s = x.val + 1)

theorem markMatches (x : u.Letter j) (s : u.Row) :
    u.matchesLetter j x s = true ↔
      (u.R.letterAt j x).map (fun m => (Sum.inr m : u.Row)) = some s := by
  rw [matchesLetter,decide_eq_true_eq]
  constructor
  · rintro ⟨h,k⟩
    cases s with
    | inl b => exact (Nat.succ_ne_zero _ k.symm).elim
    | inr m =>
      have e : m.1.1 = j := Subtype.ext h
      subst j
      have f : m.2.val = x := Fin.ext (Nat.succ.inj k)
      subst x
      rw [u.R.letterAt_self m.1 m.2]
      rfl
  · intro h
    cases e : u.R.letterAt j x with
    | none => rw [e] at h; contradiction
    | some m =>
      rw [e] at h
      cases h
      have t := RowPoints.origin u.R j x m e
      exact ⟨congrArg Subtype.val t.1,congrArg Nat.succ t.2⟩

theorem markSearch (x : u.Letter j) :
    u.sites.find? (u.matchesLetter j x) =
      (u.R.letterAt j x).map (fun m => (Sum.inr m : u.Row)) := by
  cases e : u.sites.find? (u.matchesLetter j x) with
  | some s => exact ((u.markMatches j x s).mp (List.find?_some e)).symm
  | none =>
    cases k : u.R.letterAt j x with
    | none => rfl
    | some m =>
      have t := (u.markMatches j x (.inr m)).mpr (by rw [k]; rfl)
      exact (List.find?_eq_none.mp e _ ((u.R.positionOrder u.c u.main u.O).complete _) t).elim

end Input

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
