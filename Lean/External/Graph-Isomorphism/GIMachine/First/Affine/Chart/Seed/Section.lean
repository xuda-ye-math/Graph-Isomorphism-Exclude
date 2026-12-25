module

public import GIMachine.First.Affine.Chart.Basic
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Ordered lifts of the numbered simple factor

The right regular action runs on the factor. Generator words are
evaluated upstairs so each row still has an ambient permutation table.
Projection preserves the order used by the factor numbering.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open GI.Tables GI.Tables.Fixed

variable {d s : ℕ} {H : Type} [Group H] (u : Joint.Section d s H) (w : u.Seed)

abbrev sectionProject : w.K →* w.T := u.project.subgroupMap w.K

abbrev sectionAction : RightAction w.K w.T :=
  (Numbering.regular w.T).comap (sectionProject u w)

theorem sectionGenerators_map :
    w.groupGens.map (sectionProject u w) = w.generators := by
  apply w.T.subtype_injective.list_map
  rw [Joint.Section.Seed.generators, inside_map, List.map_map]
  change w.groupGens.map (u.project ∘ w.K.subtype) = _
  rw [← List.map_map, Joint.Section.Seed.groupGens, inside_map]

def sectionRoots : List w.K :=
  letI := w.equality
  Sift.stages (sectionAction u w) 1 w.groupGens w.order

theorem sectionRoots_map :
    (sectionRoots u w).map (u.project.subgroupMap w.K) =
      letI := w.equality
      Numbering.elements w.generators w.order := by
  let := w.equality
  change (Sift.stages (sectionAction u w) 1 w.groupGens w.order).map (sectionProject u w) =
    Numbering.elements w.generators w.order
  rw [sectionAction, Sift.stages_map, sectionGenerators_map, Numbering.elements]

theorem sectionRoots_length : (sectionRoots u w).length = w.order := by
  let := w.equality
  have hl := congrArg List.length (sectionRoots_map u w)
  rw [List.length_map] at hl
  refine hl.trans ?_
  have : Finite H := Finite.of_injective u.base.action u.base.injective
  let e := Numbering.lookup w.generators w.order w.generates w.exact_order.symm
  exact (Nat.card_fin _).symm.trans ((Nat.card_congr e.symm).trans w.exact_order.symm)

end GI.RAM.First.Affine.Chart.Seed
