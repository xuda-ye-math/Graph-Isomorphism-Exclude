module

public import Isomorphism.LogSquared.CoordinateRAM.PointHeavyRead

@[expose] public section

/-! # Identify an occupied letter color by its active slot and four membership bits -/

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


open GI.RAM.Quartic

namespace Input
variable (u : Input)

def shade : u.Row → Fin 4 → Bool :=
  Sum.elim (fun _ _ => false) (fun z => z.1.2.val.val)

theorem key_eq (a b : Atoms.Key u.R.labels) :
    a = b ↔ a.1.val = b.1.val ∧ a.2.val.val = b.2.val.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  rintro ⟨he,hc⟩
  have h : i = j := Subtype.ext he
  subst j
  have e : k = l := Subtype.ext (Subtype.ext hc)
  rw [e]

end Input

namespace Branch
variable (v : Branch)

theorem letter_tag (x : v.z.Row) :
    v.board.A.letter (v.board.A.color x) ↔ v.z.tag x ≠ 0 := by
  cases x with
  | inl => exact iff_of_false Bool.false_ne_true (fun h => h rfl)
  | inr => exact iff_of_true rfl (Nat.succ_ne_zero _)

theorem letter_eq (x y : v.z.Row) (h : v.board.A.letter (v.board.A.color y)) :
    v.board.A.color x = v.board.A.color y ↔ v.z.tag x ≠ 0 ∧
      v.z.origin x = v.z.origin y ∧ v.z.shade x = v.z.shade y := by
  cases y with
  | inl => exact ((v.letter_tag _).mp h rfl).elim
  | inr b =>
    cases x with
    | inl => exact iff_of_false (fun e => Sum.inl_ne_inr e) (fun t => t.1 rfl)
    | inr a =>
      exact Sum.inr.injEq _ _ |>.to_iff |>.trans ((v.z.key_eq a.1 b.1).trans
        (and_iff_right (Nat.succ_ne_zero _)).symm)

end Branch

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
