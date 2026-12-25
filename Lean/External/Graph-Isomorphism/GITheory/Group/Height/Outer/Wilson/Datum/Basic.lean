module

public import GITheory.Group.Wilson.Action.Dihedral.Coordinates
public import GITheory.Group.Height.Outer.Geck.Bruhat.Basic

@[expose] public section

/-!
# Bruhat datum for Wilson's large Ree group

The positive roots form the first half of the cycle. Reflection in
root zero is represented by the first involution, and reflection in
root seven by the second.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

noncomputable def datum : Geck.Bruhat.Datum (group τ) (Fin 16) where
  pos i := i.val < 8
  neg i := i + 8
  simple := {0,7}
  X := X hτ
  N := N τ
  H := H τ
  σ := rootPerm τ
  rep i := if i.val = 0 then rhoN τ else sigmaN τ

theorem datum_simple (i : (datum hτ).simple) : i.val = 0 ∨ i.val = 7 := i.property

theorem datum_rep_zero (i : (datum hτ).simple) (hi : i.val = 0) :
    (datum hτ).rep i = rhoN τ := ite_eq_left hi

theorem datum_rep_seven (i : (datum hτ).simple) (hi : i.val = 7) :
    (datum hτ).rep i = sigmaN τ := ite_eq_right (hi.symm ▸ (by decide : (7 : Fin 16) ≠ 0))

theorem datum_involutive : Function.Involutive (datum hτ).neg := by
  change ∀ i : Fin 16, i + 8 + 8 = i
  decide

theorem datum_sign : ∀ i, (datum hτ).pos ((datum hτ).neg i) ↔ ¬ (datum hτ).pos i := by
  change ∀ i : Fin 16, (i + 8).val < 8 ↔ ¬ i.val < 8
  decide

theorem datum_simple_pos (i : (datum hτ).simple) : (datum hτ).pos i := by
  change i.val.val < 8
  rcases datum_simple hτ i with hi | hi <;> rw [hi] <;> decide

theorem datum_flip (i : (datum hτ).simple) :
    (datum hτ).σ ((datum hτ).rep i) i = (datum hτ).neg i := by
  change rootPerm τ ((datum hτ).rep i) i.val = i.val + 8
  rcases datum_simple hτ i with hi | hi
  · rw [datum_rep_zero hτ i hi,rootPerm_rhoN,hi]
    rfl
  rw [datum_rep_seven hτ i hi,rootPerm_sigmaN,hi]
  rfl

theorem datum_preserve (i : (datum hτ).simple) (j : Fin 16)
    (hj : (datum hτ).pos j) (hne : j ≠ i.val) :
    (datum hτ).pos ((datum hτ).σ ((datum hτ).rep i) j) := by
  change (rootPerm τ ((datum hτ).rep i) j).val < 8
  rcases datum_simple hτ i with hi | hi
  · rw [datum_rep_zero hτ i hi,rootPerm_rhoN]
    exact rhoPerm_pos j hj (hi ▸ hne)
  rw [datum_rep_seven hτ i hi,rootPerm_sigmaN]
  exact sigmaPerm_pos j hj (hi ▸ hne)

end GI.Wilson
