module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Split

@[expose] public section

/-!
# Numbering a small image from a list of representatives

The representative list may have repetitions. Its images cover the
label type, and two representatives can be compared without naming
that type. Keeping their first occurrences gives a bijection and a
table for each induced permutation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

structure Labels where
  H : Type
  [group : Group H]
  X : Type
  [finite : Fintype X]
  [dec : DecidableEq X]
  ρ : RightAction H X
  x : X
  l : List H
  full : ∀ y, y ∈ l.map (ρ.act x)
  n : ℕ
  u : H →* Perm n

namespace Labels

attribute [instance] group finite dec

variable (L : Labels)

abbrev point := L.ρ.act L.x
abbrev reps := Sift.prune L.ρ L.x L.l
abbrev m := Fintype.card L.X

def order : Tables.Subset.Domain L.X :=
  ⟨L.reps.map L.point,Sift.prune_nodup _ _ _,fun y =>
    (Sift.prune_images _ _ _ y).mpr (L.full y)⟩

abbrev number := Ordered.number L.order
abbrev label := L.number.permCongrHom.toMonoidHom.comp L.ρ.toPerm

theorem length : L.reps.length = L.m := by
  have hl := Ordered.length L.order
  change (L.reps.map L.point).length = _ at hl
  rwa [List.length_map] at hl

def atRank (j : Fin L.m) := L.reps.get (j.cast L.length.symm)

theorem atRank_point (j : Fin L.m) :
    L.point (L.atRank j) = L.number.symm j := by
  change _ = L.order.points.get _
  unfold order
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem atRank_test (j : Fin L.m) (g : L.H) :
    L.point (L.atRank j) = L.point g ↔ j.val = (L.number (L.point g)).val := by
  rw [L.atRank_point,Equiv.symm_apply_eq,Fin.val_inj]

theorem move (g : L.H) (j : Fin L.m) :
    L.label g j = L.number (L.point (L.atRank j * g⁻¹)) := by
  change L.number (L.ρ.toPerm g (L.number.symm j)) = _
  rw [← L.atRank_point,RightAction.toPerm_apply]
  exact congrArg L.number (L.ρ.act_mul _ _ _).symm

end Labels

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

