module

public import GIReduce.Bound.LogSquared.ScalarTable.Base

@[expose] public section

/-!
# Internal matching modulo a visible cyclic subgroup

The empty table and failed assignment need no intersection.
The bound counts only the string comparisons. In particular this
is independent of the external structural passes.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Wide.Change
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} (H : Hint d R μ)
    {t : Tables.Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

variable (f : L →* Perm n) (hf : listGroup (H.lifts.map μ) = f.ker) (B : Cyclic.Block)

def compare : Answer G × ℕ :=
  let z := solve (question H a hp hd) (coordinates H f) (coordinates_exact H f hf) B
  (extract H a hp hd z.1,z.2)

def matchTable (t : Tables.Input G) (ht : t.rows ≤ d) : Answer G × ℕ :=
  if h : 1 ≤ t.rows then
    match he : t.find with
    | none => (none,0)
    | some _ => compare H (t.success he) h ht f hf B
  else (Tables.shrink R (some (Tables.Input.whole R)),0)

theorem match_good (hv : Visible μ t) : t.Good s (matchTable H f hf B t hd).1 := by
  rw [matchTable]
  split
  next h =>
    split
    next he => exact Tables.Input.failure_good t he
    next he =>
      exact extracted H (t.success he) h hd hv _
        (correct (question H (t.success he) h hd) (coordinates H f) (coordinates_exact H f hf) B).1
  next h => exact Tables.Input.empty_good R t h

theorem match_cost {D m j : ℕ} (hd' : d ≤ Listed.limit D m j) (hn : n ≤ d)
    (hs : s ≤ m^6) : (matchTable H f hf B t hd).2 ≤
    LogSquaredBudget (feeA j B.fee) (feeB j B.fee) m D := by
  rw [matchTable]
  split
  next h =>
    split
    · exact Nat.zero_le _
    next he =>
      exact cost (question H (t.success he) h hd) (coordinates H f)
        (coordinates_exact H f hf) B hd' hn hs
  · exact Nat.zero_le _

end GI.LogSquared.ScalarTable
