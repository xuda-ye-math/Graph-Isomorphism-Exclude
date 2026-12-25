module

public import GIReduce.Bound.Height.Rows.Homogeneous

@[expose] public section

/-!
# Reading a numbered axis in the original terminal residual

The map to the residual uses the original projection of the kernel.
It intertwines every element of that kernel with conjugation by its
own local value, without assuming anything about lifts outside the
chosen group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j) (i : Fin F.m)

noncomputable abbrev Residual := GI.Height.terminal (F.Part i)

noncomputable def cell : F.Total →* F.Residual i :=
  (F.filtration i).projection.comp (F.localize i)

theorem cell_value (w : F.Total) :
    (F.cell i w).val = F.localMap i (F.fromTotal w) := rfl

theorem cell_onto : Surjective (F.cell i) := by
  intro y
  obtain ⟨k,hk⟩ := (F.filtration i).projection_onto (F.localOnto i) y
  exact ⟨F.raiseSlot i k,(show F.cell i (F.raiseSlot i k) = (F.filtration i).projection k from
    Subtype.ext (F.localize_raise i k)).trans hk⟩

theorem cell_conjugate (g : F.kernel) (w : F.Total) :
    F.cell i (MulAut.conjNormal g.val w) =
      MulAut.conjNormal (F.localMap i g) (F.cell i w) := by
  apply Subtype.ext
  rw [F.cell_value,MulAut.conjNormal_apply,F.cell_value]
  change F.localMap i (g * F.fromTotal w * g⁻¹) = _
  rw [map_mul,map_mul,map_inv]

noncomputable def terminalRead (a : F.Axis) : F.Residual a.1 →* F.Atom a :=
  (F.witnessEnumeration a.1).coordinate
    ((F.filtration a.1).projection_onto (F.localOnto a.1)) a.2

theorem terminalRead_onto (a : F.Axis) : Surjective (F.terminalRead a) :=
  (F.witnessEnumeration a.1).coordinate_onto
    ((F.filtration a.1).projection_onto (F.localOnto a.1)) a.2

theorem terminalRead_apply (a : F.Axis) (w : F.Total) :
    F.terminalRead a (F.cell a.1 w) = F.axisMap a w :=
  (F.witnessEnumeration a.1).coordinate_apply
    ((F.filtration a.1).projection_onto (F.localOnto a.1)) a.2 (F.localize a.1 w)

theorem terminalRead_move (a : F.Axis) (g : F.kernel) (w : F.Total) :
    F.terminalRead a (MulAut.conjNormal (F.localMap a.1 g) (F.cell a.1 w)) =
      F.axisMap a (MulAut.conjNormal g.val w) := by
  rw [← F.cell_conjugate,F.terminalRead_apply]

theorem parent_nontrivial (a : F.Axis) : Nontrivial (F.Part a.1) := by
  let := (F.terminalRead_onto a).nontrivial
  exact (F.Residual a.1).subtype_injective.nontrivial

theorem terminal_paid (a : F.Axis) :
    Paid (height (F.Part a.1) - 1 + 1) (F.terminalRead a) := by
  have := F.parent_nontrivial a
  exact (residual.last (F.Part a.1)).2.2.1.2.2 _ _ (F.terminalRead_onto a)

end GI.Faithful.Ordinary.Frame
