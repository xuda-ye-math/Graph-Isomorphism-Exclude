module

public import GIReduce.LogSquared.Positions.TreePassiveScan

@[expose] public section

/-!
# Replace the subgroup-valued descent by a descent on generating lists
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

def descendList (d : ℕ) : ℕ → List G → List G
  | 0, l => l
  | n+1, l =>
    match firstList D K pick R l (List.range (d+1)) with
    | none => l
    | some (_,m) => descendList d n m

theorem probe_length (p : ℕ) (h : s.length ≤ Fintype.card X ^ 2) :
    (probe D K pick R s p).length ≤ Fintype.card X ^ 2 := by
  rw [probe]
  split
  · exact D.reduce_bound _
  · exact h

variable [DecidableEq (Subgroup G)]

theorem descendList_eq (d n : ℕ) :
    listGroup (descendList D K pick R d n s) = descend K pick d n (listGroup s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [descendList,first_eq,descend]
    cases first K pick d (listGroup s) with
    | none => rfl
    | some p =>
      change listGroup (descendList D K pick R d n (probe D K pick R s p)) = _
      rw [ih,probe_eq]

omit [DecidableEq (Subgroup G)] in
theorem descendList_bound (d n : ℕ) (h : s.length ≤ Fintype.card X ^ 2) :
    (descendList D K pick R d n s).length ≤ Fintype.card X ^ 2 := by
  classical
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [descendList,first_eq]
    cases first K pick d (listGroup s) with
    | none => exact h
    | some p => exact ih _ (probe_length D K pick R s p h)

end Normalizers

end Passive

end Mixed
end GI.LogSquared.Positions
end

