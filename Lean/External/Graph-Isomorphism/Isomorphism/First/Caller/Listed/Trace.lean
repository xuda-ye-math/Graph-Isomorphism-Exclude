module

public import Isomorphism.First.Caller.Listed.Trials
public import Isomorphism.First.Caller.Stage.Encoding

@[expose] public section

/-!
# Exact trace and price of the tabulated alternatives

The abstract tabulation names occurrences by their positions. Reading
those positions gives the original list, so all repetitions survive.
The cost of any one trial is at most the cost of the complete dialogue.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Listed GI.Tables

variable {I : Type} {d : ℕ} {r : Rates} {w : Graph.Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} (f : w.FirstReplies h hf r)
    (D : I → Orbits.Task r w h hf) (l : List I)

def answers := l.map fun i => (D i).run f

theorem positions : (List.finRange l.length).map l.get = l := by
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem trace :
    (Tables.Listed.alternatives D l).requests f = l.flatMap (fun i => (D i).requests f) := by
  rw [Tables.Listed.alternatives,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
    Tables.Listed.array,Collect.requests]
  have e := congrArg (List.flatMap fun i => (D i).requests f) (positions l)
  rw [List.flatMap_map] at e
  exact e

theorem values : List.ofFn ((Tables.Listed.array D l).run f) = answers f D l := by
  have e := congrArg (List.map fun i => (D i).run f) (positions l)
  rw [List.map_map] at e
  rw [List.ofFn_eq_map,answers,← e]
  exact List.map_congr_left (fun i _ => Tables.Listed.array_at _ _ _ i)

theorem finish_eq :
    merged (w.firstBase h hf) (answers f D l) =
      Orbits.wire w h hf ((Tables.Listed.alternatives D l).run f) := by
  rw [Tables.Listed.alternatives,Query.run,Query.run_bind,Query.run,
    Tables.Listed.combine,values]
  rfl

theorem answers_eq :
    results (w.firstBase h hf) (answers f D l) =
      Codec.nat.put w.p ++ (Codec.nat.put l.length ++
        l.flatMap (fun i => Orbits.wire w h hf ((D i).run f))) := by
  rw [results_eq,answers,List.length_map,List.flatMap_map]
  rfl

theorem subcost {i : I} (hi : i ∈ l) :
    Orbits.cost w h hf f (D i) ≤ Orbits.cost w h hf f (Tables.Listed.alternatives D l) := by
  rw [Orbits.cost,Orbits.cost,trace]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    rw [Tables.Listed.alternatives,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,
      Tables.Listed.array,Collect.localCost]
    have e := congrArg (List.map fun j => (D j).localCost f) (positions l)
    rw [List.map_map] at e
    apply le_trans _ (Nat.le_add_left _ _)
    exact List.le_sum_of_mem (e.symm ▸ List.mem_map_of_mem hi)
  · exact Traversal.subcharge (fun j => (D j).requests f) (Resolve.volume w h hf) l hi

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
