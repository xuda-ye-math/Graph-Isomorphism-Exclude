module

public import GIMachine.First.Affine.Chart.Seed.Section

@[expose] public section

/-!
# Ordered lifts in a chief step

Specialize the regular orbit traversal to the current chart and seed.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Seed

open GI.Tables.Fixed

variable (z : Job)

abbrev project : z.w.K →* z.w.T := sectionProject z.step.context z.w

abbrev action : RightAction z.w.K z.w.T := sectionAction z.step.context z.w

theorem generators_map : z.w.groupGens.map (project z) = z.w.generators :=
  sectionGenerators_map z.step.context z.w

def roots : List z.w.K := sectionRoots z.step.context z.w

theorem roots_map :
    (roots z).map (z.step.context.project.subgroupMap z.w.K) =
      letI := z.w.equality
      Numbering.elements z.w.generators z.w.order :=
  sectionRoots_map z.step.context z.w

theorem roots_length : (roots z).length = z.w.order :=
  sectionRoots_length z.step.context z.w

end GI.RAM.First.Affine.Chart.Seed
