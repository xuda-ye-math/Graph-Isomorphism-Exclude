module

public import GIReduce.LogSquared.Positions.TreeDualImageLift
public import GIReduce.LogSquared.Positions.TreePassiveRoundCoverSeeds

@[expose] public section

/-!
# Generate the full comparison subgroup from a section and the inflation kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {G H L X Y Z : Type} [Group G] [Group H] [Group L]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [DecidableEq G] [DecidableEq H] [DecidableEq L]
    (U : Domain G X) (D : Domain H Y) (E : Domain L Z)
    (π : G →* H) (η : L →* H) (he : Surjective η) (s : Seeds G) (u : Seeds L)

def liftedRows := s.entries.map (fun g => (g,E.lift D η u.entries (π g)))

def inflationRows := liftedRows D E π η s u ++
  (sectionKernel E D η u).map (MonoidHom.inr G L)

omit [DecidableEq G] [DecidableEq H] in
include he in
theorem inflationRows_eq : listGroup (inflationRows D E π η s u) = bridge π η := by
  let l := liftedRows D E π η s u
  let b := MonoidHom.fst G L
  have hs : listGroup l ≤ bridge π η := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    exact (E.lift_eq D η u.entries u.top he (π g)).symm
  have ht : (listGroup l).map b = ⊤ := by
    rw [← listGroup_map]
    simpa [l,liftedRows,b,List.map_map,Function.comp_def] using s.top
  have hmap : (listGroup l).map b = (bridge π η).map b :=
    le_antisymm (Subgroup.map_mono hs) (ht.symm ▸ le_top)
  rw [inflationRows,listGroup_append,listGroup_map,sectionKernel_eq,MonoidHom.ker_rangeRestrict]
  refine (congrArg (fun A => listGroup l ⊔ A) ?_).trans (generated_by_image_kernel b hs hmap)
  ext ⟨g,y⟩
  constructor
  · rintro ⟨z,hz,h⟩
    change (1,z) = (g,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨(map_one π).trans (MonoidHom.mem_ker.mp hz).symm,rfl⟩
  rintro ⟨ha,hg⟩
  change g = 1 at hg
  subst g
  exact ⟨y,MonoidHom.mem_ker.mpr ((show π 1 = η y from ha).symm.trans (map_one π)),rfl⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

