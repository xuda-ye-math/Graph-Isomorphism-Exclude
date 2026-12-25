module

public import GIReduce.Table.One.Expand

@[expose] public section

/-!
# Closing the short-table reduction

Any implementation of the four local intersection services suffices for
a compatible table whose number of rows is at most the degree bound.
This includes the failure and empty-domain cases. No general table service
is used by this algorithm.
-/

namespace GI.Tables.One

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {p : Parameters}
    (R : Numbered d s G) (t : Tables.Input G) (hd : t.rows ≤ d) (S : Services p d) (e : ℕ)

def rates (e : ℕ) : Rates := ⟨prices e, ⟨0, 0⟩, e⟩

def solve : Result (Answer G) :=
  Batch.execute (fun q : (rates e).Request R t => q.val.solve R S e) t.rows
    (expand (rates e) R t t hd)

theorem solve_correct (hc : S.Correct) : t.Good s (solve R t hd S e).answer := by
  rw [solve, Batch.execute_answer]
  apply correct
  exact fun q _ => q.val.solve_correct R S e hc

theorem solve_cost (h : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (solve R t hd S e).tree.cost ≤
      ((rates e).tableWork p).eval (Scales.mk d).F (t.measure R) := by
  have ht := within (rates e) R t t hd
    (fun q => (q.val.solve R S e).answer)
  have he : (rates e).mixed = prices e := rfl
  rw [show (rates e).operation = e from rfl, ← prices_limits e _ (Scales.mk d), ← he] at ht
  rw [solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    ht _ (shortWork p e) (fun q _ => q.val.solve_cost R S e h hc hp)

end GI.Tables.One
