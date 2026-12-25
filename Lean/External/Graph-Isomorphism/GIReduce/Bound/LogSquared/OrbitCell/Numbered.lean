module

public import GIReduce.Bound.LogSquared.Active.Blocks
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Numbered

@[expose] public section

/-!
# The shortened permutation action of a single orbit stabilizer
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Faithful GI.FiniteAlgebra.Transport
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

abbrev stabilizerImage := (localPerm s O z).range

theorem bounded : GammaHat d (stabilizerImage s O z) :=
  N.bounded.section_of (w.orbit_section s O _
    ((w.orbitPerm_kernel s O).ge.trans (local_kernel s O z).ge))

abbrev project : w.OrbitStab s O →* stabilizerImage s O z :=
  (localPerm s O z).rangeRestrict

theorem project_onto : Function.Surjective (project s O z) :=
  (localPerm s O z).rangeRestrict_surjective

def localDomain : GI.Service.Domain (stabilizerImage s O z) (Fin (width s O z)) where
  ρ := RightAction.ofPerm (stabilizerImage s O z).subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact (stabilizerImage s O z).subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def numbered : Numbered d (width s O z) (stabilizerImage s O z) where
  action := (stabilizerImage s O z).subtype
  injective := (stabilizerImage s O z).subtype_injective
  gens := (localDomain s O z).reduce ((w.orbitGens s O).map (project s O z))
  generated := by
    rw [GI.Service.Domain.reduce_eq,listGroup_map,w.orbitGens_eq,
      Subgroup.map_top_of_surjective _ (project_onto s O z)]
  classBound := bounded s O z

theorem numbered_short : (numbered s O z).gens.length ≤ width s O z ^ 2 := by
  dsimp only [numbered]
  exact (GI.Service.Domain.reduce_bound _ _).trans_eq (congrArg (· ^ 2) (Fintype.card_fin _))

theorem numbered_le : (numbered s O z).gens.length ≤ Fintype.card P ^ 2 := by
  dsimp only [numbered,GI.Service.Domain.reduce]
  refine (compressWith_sublist _ _).length_le.trans ?_
  rw [List.length_map]
  exact w.orbitGens_length s O

def lifts : Lifts (project s O z) (listGroup (w.orbitGens s O)) :=
  let D := N.numberedDomain.restrict (w.OrbitStab s O)
  Lifts.compute D.ρ.toPerm (numbered s O z).action D.faithful
    (numbered s O z).injective (project s O z) (w.orbitGens s O)

theorem lifts_maps (g : stabilizerImage s O z) :
    project s O z ((lifts s O z).pick g) = g := by
  apply (lifts s O z).maps
  rw [w.orbitGens_eq,Subgroup.map_top_of_surjective _ (project_onto s O z)]
  exact Subgroup.mem_top _

end GI.LogSquared.Affine.Marker
end
