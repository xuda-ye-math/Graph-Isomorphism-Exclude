module

public import GIReduce.LogSquared.Positions.TreeRowTable
public import GIReduce.Position.Batches.Conjunction

@[expose] public section

/-!
# Intersect the prescribed ordered answers inside one fixed quotient coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Schedule
open Coupling
variable {G I : Type} [Group G] {W : RightAction G I} [DecidableEq I]
    (D : Schedule W) (P : G → I → Prop)
variable (M : D.Table P) (meet : ∀ q : Pair G, q.Reply)

def branch (t : G) := combine (some ⟨D.gens,t⟩) (D.rows.map fun i => D.entry P M i t)

theorem branch_count (t : G) : ((D.branch P M t).requests meet).length ≤ D.rows.length :=
  (combine_count meet _ _).trans_eq (List.length_map _)

theorem branch_iff (t g : G) :
    g ∈ answers ((D.branch P M t).run meet) ↔ g*t⁻¹ ∈ listGroup D.gens ∧ ∀ i, P g i := by
  rw [branch,combine_iff]
  refine and_congr_right fun h => ?_
  constructor
  · intro hall i
    have hi := hall _ (List.mem_map_of_mem (f := fun j => D.entry P M j t) (D.all i))
    rw [(D.entry_ok P M i t).1] at hi
    exact hi.2
  · intro hall a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    rw [(D.entry_ok P M i t).1]
    exact ⟨D.same i g t h,hall i⟩

def successes := D.reps.filterMap fun t => (D.branch P M t).run meet

theorem success_exact :
    (⋃ z ∈ D.successes P M meet, z.solutions) = {g | ∀ i, P g i} := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨t,_,ht⟩ := List.mem_filterMap.mp hz
    exact ((D.branch_iff P M meet t g).mp (by rw [ht]; exact hg)).2
  · intro hg
    obtain ⟨t,ht,he⟩ := D.covers g
    have hz := (D.branch_iff P M meet t g).mpr ⟨he,hg⟩
    cases h : (D.branch P M t).run meet with
    | none => rw [h] at hz; exact False.elim hz
    | some z =>
      rw [h] at hz
      exact ⟨z,List.mem_filterMap.mpr ⟨_,ht,h⟩,hz⟩

end Schedule
end Batch

end Mixed
end GI.LogSquared.Positions
end

