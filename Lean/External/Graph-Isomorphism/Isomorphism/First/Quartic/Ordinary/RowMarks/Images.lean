module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Position
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Sizes
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Membership

@[expose] public section

/-!
# Tables for the isomorphism between two simple images

A generating list on the total witness produces generators of the
source atom. Conjugating the same list in the ambient cover, then
projecting to the moved atom, gives the corresponding images. This
paired list suffices to transport an arbitrary source element.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis)

def image_roots := (generators F).map (F.axisMap a)

theorem image_generated : listGroup (image_roots F a) = ⊤ := by
  rw [image_roots,listGroup_map,generated,Subgroup.map_top_of_surjective _ (F.axis_onto a)]

theorem source_map :
    (image_roots F a).map (model F a).act = (generators F).map (action (simple F a)) := by
  unfold image_roots
  erw [List.map_map]
  rfl

variable (g : j.cover.group)

def moved_action : F.Atom a →* Perm (model F (F.axisMove g a)).n :=
  (model F (F.axisMove g a)).act.comp (F.axisIso g a).toMonoidHom

def moved_generators := (generators F).map (MulAut.conjNormal g : MulAut F.Total)

theorem moved_map :
    (image_roots F a).map (moved_action F a g) =
      (moved_generators F g).map (action (simple F (F.axisMove g a))) := by
  unfold image_roots moved_generators
  erw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro u _
  exact congrArg (model F (F.axisMove g a)).act (F.axisIso_map g a u)

theorem gen_conjugates :
    (moved_generators F g).map (total F).act =
      ((generators F).map (total F).act).map (fun u => g.val * u * g.val⁻¹) := by
  unfold moved_generators
  erw [List.map_map,List.map_map]
  exact List.map_congr_left (fun u _ => total_conjugate F g u)

end

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
