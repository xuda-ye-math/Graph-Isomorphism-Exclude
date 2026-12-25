module

public import GIReduce.Bound.Ordinary.Nonprincipal.Mask
public import GIReduce.Abelian.Preliminary.Cover.Run

@[expose] public section

/-!
# A single preliminary chart for the orbit equation

The independent copies of the original kernel generate the entire
kernel of the chart top. The synchronized permutation chart is already
faithful on the denoted group. Its denominator list is empty.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary GI.FiniteAlgebra GI.FiniteAlgebra.Transport

def orbitRoots :=
  ((w.orbitMatrix (q.gamma F) (q.orbitProjection F)).insertAll (List.finRange _)
    (fun _ => asMembers (q.Γ F) (q.gamma F) rfl)).map (q.orbitAction F w).rangeRestrict

theorem orbitRoots_length : (q.orbitRoots F w).length =
    (w.orbitLayer (q.gamma F)).count * (q.gamma F).length := by
  simp only [orbitRoots,Projection.Rows.insertAll,List.length_map,List.length_flatMap,
    asMembers,List.length_attach,List.map_const',List.sum_replicate,List.length_finRange,
    smul_eq_mul]

theorem orbitRead_apply (z : (w.orbitMatrix (q.gamma F) (q.orbitProjection F)).group) :
    q.orbitRead F w ((q.orbitAction F w).rangeRestrict z) = (w.orbitMatrix (q.gamma F) (q.orbitProjection F)).outer z :=
  ChartAnswer.readTop_apply (w.orbitMatrix (q.gamma F) (q.orbitProjection F)).outer (q.orbitAction F w) _ _ _ _ _ z

theorem orbitRoots_generated : listGroup (q.orbitRoots F w) = (q.orbitRead F w).ker := by
  let S := w.orbitMatrix (q.gamma F) (q.orbitProjection F)
  let k := asMembers (q.Γ F) (q.gamma F) rfl
  have hk : listGroup k = ⊤ := asMembers_generated _ _ _
  have hu : listGroup (S.insertAll (List.finRange _) (fun _ => k)) = S.outer.ker := by
    apply S.insert_eq _ List.mem_finRange _ _ le_rfl
    exact fun _ => iff_of_true (MonoidHom.mem_ker.mpr rfl) (fun _ => hk.ge (Subgroup.mem_top _))
  rw [orbitRoots,listGroup_map,hu]
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [MonoidHom.mem_ker,q.orbitRead_apply]
    exact hz
  intro y hy
  obtain ⟨z,rfl⟩ := (q.orbitAction F w).rangeRestrict_surjective y
  rw [MonoidHom.mem_ker,q.orbitRead_apply] at hy
  exact ⟨z,hy,rfl⟩

def orbitPresentation : GI.Abelian.Preliminary.Cover.Chart (q.OrbitCover F w) (q.top F).range
    (q.OrbitRows F w) (q.orbitDegree F w) where
  view := chartDomain _
  top := q.orbitRead F w
  roots := q.orbitRoots F w
  generated := q.orbitRoots_generated F w
  invisible := []
  clip := q.orbitClip F w
  rows := List.finRange _
  complete := List.mem_finRange

theorem orbitPresentation_valid :
    (q.orbitPresentation F w).Valid (q.orbitInterpret F w hn) (q.orbitStructure F w hn).top
      (q.orbitStructure F w hn).product := by
  refine ⟨q.orbitRead_eq F w hn,(q.orbitInterpret_bijective F w hn).2,?_,q.orbit_clips F w hn⟩
  rw [(MonoidHom.ker_eq_bot_iff _).mpr (q.orbitInterpret_bijective F w hn).1]
  change listGroup ([] : List (q.OrbitCover F w)) = ⊥
  simp [listGroup]

def orbitLifts (y : q.OrbitQuestion F w) :
    GI.Faithful.Lifts (q.orbitPresentation F w).top y.left :=
  GI.Faithful.Lifts.compute (q.OrbitCover F w).subtype (q.top F).range.subtype
    (q.OrbitCover F w).subtype_injective (q.top F).range.subtype_injective (q.orbitRead F w) y.first

end GI.Faithful.Ordinary.Elementary.Task
