module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Letters
public import GIReduce.Bound.Ordinary.Nonprincipal.Cells
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-!
# The compressed permutation presentation of the orbit image

Map the shortened Schreier generators to their local image and
compress again on its own numbered domain. Retain the graph of the
original generators for the inverse and kernel calculations.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.Faithful

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

abbrev orbitProject : w.OrbitStab s O →* w.OrbitPermImage s O :=
  (w.orbitPerm s O).rangeRestrict

theorem orbitProject_onto : Function.Surjective (w.orbitProject s O) :=
  (w.orbitPerm s O).rangeRestrict_surjective

def orbitDomain : GI.Service.Domain (w.OrbitPermImage s O) (Fin (w.orbitWidth s O)) where
  ρ := RightAction.ofPerm (w.OrbitPermImage s O).subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact (w.OrbitPermImage s O).subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def orbitNumbered : Numbered d (w.orbitWidth s O) (w.OrbitPermImage s O) where
  action := (w.OrbitPermImage s O).subtype
  injective := (w.OrbitPermImage s O).subtype_injective
  gens := (w.orbitDomain s O).reduce ((w.orbitGens s O).map (w.orbitProject s O))
  generated := by
    rw [GI.Service.Domain.reduce_eq,listGroup_map,w.orbitGens_eq,
      Subgroup.map_top_of_surjective _ (w.orbitProject_onto s O)]
  classBound := w.orbitPermImage_class s O

theorem orbitNumbered_short : (w.orbitNumbered s O).gens.length ≤ w.orbitWidth s O ^ 2 := by
  dsimp only [orbitNumbered]
  exact (GI.Service.Domain.reduce_bound _ _).trans_eq (congrArg (· ^ 2) (Fintype.card_fin _))

theorem orbitNumbered_le : (w.orbitNumbered s O).gens.length ≤ Fintype.card P ^ 2 := by
  dsimp only [orbitNumbered,GI.Service.Domain.reduce]
  refine (compressWith_sublist _ _).length_le.trans ?_
  rw [List.length_map]
  exact w.orbitGens_length s O

def orbitLifts : Lifts (w.orbitProject s O) (listGroup (w.orbitGens s O)) :=
  let D := N.numberedDomain.restrict (w.OrbitStab s O)
  Lifts.compute D.ρ.toPerm (w.orbitNumbered s O).action D.faithful
    (w.orbitNumbered s O).injective (w.orbitProject s O) (w.orbitGens s O)

theorem orbitLifts_maps (g : w.OrbitPermImage s O) :
    w.orbitProject s O ((w.orbitLifts s O).pick g) = g := by
  apply (w.orbitLifts s O).maps
  rw [w.orbitGens_eq,Subgroup.map_top_of_surjective _ (w.orbitProject_onto s O)]
  exact Subgroup.mem_top _

theorem orbitLifts_kernel : listGroup (w.orbitLifts s O).kernel = (w.orbitPerm s O).ker := by
  rw [Lifts.kernel_eq,w.orbitGens_eq,top_inf_eq,orbitProject,MonoidHom.ker_rangeRestrict]

theorem orbitGraph_bound :
    (Lifts.graphList (w.orbitProject s O) (w.orbitGens s O)).length ≤ Fintype.card P ^ 2 := by
  rw [Lifts.graphList,List.length_map]
  exact w.orbitGens_length s O

theorem orbitLifts_bound :
    (w.orbitLifts s O).kernel.length ≤ Fintype.card P ^ 2 +
      (w.orbitWidth s O + Fintype.card P) * (Fintype.card P + w.orbitWidth s O) :=
  (Lifts.kernelList_length _ (w.orbitNumbered s O).action
    (N.numberedDomain.restrict (w.OrbitStab s O)).faithful (w.orbitProject s O)
    (w.orbitGens s O)).trans (Nat.add_le_add_right (w.orbitGens_length s O) _)

end GI.Vector.Affine.Job.Seed
