module

public import GITheory.Abelian.Preliminary.Chart
public import GITheory.Group.Services.Search.Domain
public import GITheory.Group.Maps.Compute
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Lifting a denoted preliminary answer through paired sifting

Only the original source and the chart need faithful permutation actions.
A short generating list for the chart denominator permits every image
element to be lifted within the simultaneous source. No action on the
abstract quotient is inspected by the algorithm.
-/

namespace GI.Abelian.Preliminary

open GI.FiniteAlgebra.Transport GI.Service

variable {D H G X Y : Type*} [Group D] [Group H] [Group G]
  (e : D →* H) (s : List D) (r : List H)

def graph := s.map (fun g => (g,e g)) ++ productGenerators ([] : List D) r

theorem graph_length : (graph e s r).length = s.length + r.length := by
  simp [graph,productGenerators]

theorem graph_generated (q : H →* G) (hs : listGroup s = ⊤) (hr : listGroup r = q.ker) :
    listGroup (graph e s r) = equalPairs (q.comp e) q := by
  rw [graph,listGroup_append,listGroup_product,hr,
    show listGroup ([] : List D) = ⊥ by simp [listGroup]]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    rfl
  rw [List.map_map]
  change listGroup (s.map id) = ⊤
  rw [List.map_id,hs]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (U : Domain D X) (V : Domain H Y)

def pullCoset (b : GeneratorCoset H) : GeneratorCoset D :=
  ⟨Paired.pullList U.ρ V.ρ U.points V.points (graph e s r) b.generators,
   Paired.lift U.ρ V.ρ U.points V.points (graph e s r) b.rep⟩

theorem pull_length (b : GeneratorCoset H) :
    (pullCoset e s r U V b).generators.length ≤
      b.generators.length + (s.length + r.length + (Fintype.card Y + Fintype.card X) *
        (Fintype.card X + Fintype.card Y)) := by
  have h := Paired.kernelList_length _ _ _ _ U.covers V.covers U.faithful V.faithful (graph e s r)
  rw [graph_length,U.length,V.length] at h
  rw [pullCoset,Paired.pullList,List.length_append,List.length_map]
  exact Nat.add_le_add_left h _

variable (q : H →* G) (hs : listGroup s = ⊤) (hr : listGroup r = q.ker)

include hs hr

theorem pull_exact (b : GeneratorCoset H) (hb : q '' b.solutions ⊆ (q.comp e).range) :
    (pullCoset e s r U V b).solutions = (q.comp e) ⁻¹' (q '' b.solutions) := by
  have ho : q b.rep ∈ (q.comp e).range := hb ⟨_,mem_rightSet_self _ _,rfl⟩
  have hg (g : H) (h : g ∈ b.generators) : q g ∈ (q.comp e).range := by
    apply ((q.comp e).range.mul_mem_cancel_right ho).mp
    rw [← map_mul]
    exact hb ⟨_,(mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure h),rfl⟩
  have hp := graph_generated e s r q hs hr
  have h₁ := Paired.pullList_correct _ _ _ _ U.covers V.covers U.faithful V.faithful _ hp _ hg
  have h₂ := Paired.lift_correct _ _ _ _ U.covers V.covers U.faithful V.faithful _ hp _ ho
  rw [pullCoset,GeneratorCoset.solutions,GeneratorCoset.solutions,project_coset]
  rw [h₁,listGroup_map]
  ext g
  rw [Set.mem_preimage,mem_rightSet,mem_rightSet,Subgroup.mem_comap,map_mul,map_inv,h₂]

theorem pull_answer (b : Option (GeneratorCoset H))
    (hb : q '' answers b ⊆ (q.comp e).range) :
    answers (b.map (pullCoset e s r U V)) = (q.comp e) ⁻¹' (q '' answers b) := by
  cases b with
  | none => simp [answers,GeneratorCoset.interpret,CosetAnswer.solutions]
  | some b => exact pull_exact e s r U V q hs hr b hb

end GI.Abelian.Preliminary
