module

public import Isomorphism.LogSquared.LocalRAM.ShortPanel
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Child

@[expose] public section

/-!
# Full cover orbits for the anchor and the retention test

The anchor is chosen under the whole cover. The kernel orbits used
for row numbering could select a different anchor.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Thin

open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables GI.Tables.Fixed

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

abbrev coverView (j : Internal d) : Atom.View where
  G := j.cover.group
  X := Fin j.degree
  D := j.base.domain
  n := j.degree
  e := Equiv.refl _
  order := by
    change (List.finRange j.degree).map id = _
    rw [List.map_id]

theorem cover_act (j : Internal d) : (coverView j).act = j.cover.group.subtype := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom ((RightAction.ofPerm j.cover.group.subtype).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

abbrev wholeSystem {n : ℕ} (a : RightAction j.cover.group (Fin n)) : Orbits.System where
  v := coverView j
  n := n
  ρ := a
  U := ⊤
  gens := j.cover.generators
  generates := j.cover.generated

abbrev slots := wholeSystem (j := j) (Marks.positions F b)
abbrev marks := wholeSystem (j := j) (Marks.marks F b)

theorem same (p q : F.Mark b) : Marks.Same F b p q ↔
    (marks F b).labels (F.markNumber b p) = (marks F b).labels (F.markNumber b q) := by
  let _ := OrbitLayer.test (Marks.marks F b) j.cover.generators j.cover.generated
  rw [Marks.same_marks]
  exact (BlockIndex.code_eq _ _ _).symm

end Thin

end Bilateral
end GI.LogSquared.Wide.Wire
end
