module

public import GIReduce.LogSquared.Positions.TreePassiveProbe

@[expose] public section

/-!
# Find the first proper normalizer and retain its compressed generator list
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace Normalizers
open GI.Service GI.Supplement
variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (K : Subgroup G) (pick : Chooser K)

variable (R : Routine K pick) (s : List G)

def firstList : List ℕ → Option (ℕ × List G)
  | [] => none
  | p :: ps =>
      let l := probe D K pick R s p
      if decreases D s l then some (p,l) else firstList ps

theorem test (p : ℕ) : decreases D s (probe D K pick R s p) ↔
    step K pick (listGroup s) p ≠ listGroup s := by
  have hl : listGroup (probe D K pick R s p) ≤ listGroup s :=
    (probe_eq D K pick R s p).le.trans (step_le _ _ _ _)
  rw [decreases_iff D s _ hl,probe_eq]

variable [DecidableEq (Subgroup G)]

theorem firstList_eq (l : List ℕ) :
    firstList D K pick R s l =
      (l.find? fun p => decide (step K pick (listGroup s) p ≠ listGroup s)).map
        fun p => (p,probe D K pick R s p) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [firstList,List.find?_cons]
    by_cases hp : step K pick (listGroup s) p ≠ listGroup s
    · simp only [decide_eq_true hp,(test D K pick R s p).mpr hp,ite_true,Option.map_some]
    · rw [ite_eq_right (mt (test D K pick R s p).mp hp),ih]
      simp [hp]

theorem first_eq (d : ℕ) :
    firstList D K pick R s (List.range (d+1)) =
      (first K pick d (listGroup s)).map fun p => (p,probe D K pick R s p) :=
  firstList_eq D K pick R s _

end Normalizers

end Passive

end Mixed
end GI.LogSquared.Positions
end

