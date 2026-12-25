module

public import GIReduce.Bound.Ordinary.Nonprincipal.Summands

@[expose] public section

/-!
# Short stabilizer generators and orbit quotient coordinates

Compute a Schreier list on the numbered orbit set. For the joint fixed
space concatenate the factor generators in this orbit and compress on
the original faithful permutation domain, then solve linear equations.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

open Transport GI.Service ChiefStep

def orbitSchreier := N.domain.reduce (Sift.stabilizerList (w.orbitLayer s).action O N.gens)

theorem orbitSchreier_eq : listGroup (w.orbitSchreier s O) = w.OrbitStab s O := by
  rw [orbitSchreier,N.domain.reduce_eq,Sift.stabilizerList_correct,N.generated,top_inf_eq]
  rfl

def orbitGens : List (w.OrbitStab s O) :=
  asMembers _ (w.orbitSchreier s O) (w.orbitSchreier_eq s O)

theorem orbitGens_eq : listGroup (w.orbitGens s O) = ⊤ := asMembers_generated _ _ _

theorem orbitGens_length : (w.orbitGens s O).length ≤ Fintype.card P ^ 2 := by
  rw [orbitGens,asMembers,List.length_map,List.length_attach]
  exact N.domain.reduce_bound _

def orbitLiftGens : List N.G :=
  N.domain.reduce ((w.points.filter (fun i => decide (w.orbitOf s i = O))).flatMap w.factorGens)

theorem orbitLiftGens_length : (w.orbitLiftGens s O).length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

theorem orbitLiftGens_eq : listGroup (w.orbitLiftGens s O) = w.orbitLift s O := by
  rw [orbitLiftGens,N.domain.reduce_eq]
  apply le_antisymm
  · rw [listGroup,closure_le]
    intro g hg
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp hg
    apply w.in_orbitLift s (of_decide_eq_true (List.mem_filter.mp hi).2)
    rw [← w.factorGens_eq]
    exact subset_closure ha
  · refine iSup₂_le fun i hi => ?_
    rw [← w.factorGens_eq i,listGroup,closure_le]
    intro g hg
    exact subset_closure (List.mem_flatMap.mpr
      ⟨i,List.mem_filter.mpr ⟨w.complete i,decide_eq_true hi⟩,hg⟩)

def orbitRows : List N.V := fixedRows N.action N.coords (w.orbitLiftGens s O) []

theorem orbitRows_length : (w.orbitRows s O).length = N.coords.gens.length :=
  fixedRows_length _ _ _ _

theorem orbitRows_span : rowSpan (ZMod p) (w.orbitRows s O) = (w.orbitSystem s).window O := by
  ext v
  rw [orbitRows,fixedRows_correct]
  have he : rowSpan (ZMod p) ([] : List N.V) = ⊥ := by simp [rowSpan]
  simp only [he,Submodule.mem_bot,sub_eq_zero]
  change _ ↔ w.orbitLift s O ≤ N.action.vectors.stabilizer v
  rw [← w.orbitLiftGens_eq s O,listGroup,closure_le]
  rfl

def orbitCoords : Coordinates (ZMod p) ((w.orbitSystem s).Component O) :=
  show Coordinates (ZMod p) (N.V ⧸ (w.orbitSystem s).window O) from
    w.orbitRows_span s O ▸ N.coords.outside (w.orbitRows s O)

theorem orbit_lengths : (w.orbitCoords s O).gens.length = N.coords.gens.length ∧
    (w.orbitCoords s O).tests.length = N.coords.tests.length := by
  have h (U : Submodule (ZMod p) N.V) (he : rowSpan (ZMod p) (w.orbitRows s O) = U) :
      let a : Coordinates (ZMod p) (N.V ⧸ U) := he ▸ N.coords.outside (w.orbitRows s O)
      a.gens.length = N.coords.gens.length ∧ a.tests.length = N.coords.tests.length := by
    subst U
    exact ⟨(N.coords.cut_lengths _).2.1,(N.coords.cut_lengths _).2.2.2⟩
  exact h _ (w.orbitRows_span s O)

end GI.Vector.Affine.Job.Seed
