module

public import GIReduce.Table.First.Cost

@[expose] public section

/-!
# Flexible reply traces on the faithful first domain

Each run uses one reply function. Only replies at visited requests
must solve the corresponding short problems. The local table work and
one service charge for every occurrence are bounded for all reply
functions. The generator list may be written in any order.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {r : Rates} {p : Parameters} (T : Reduction r d) (S : Services p d)

abbrev FirstReplies (r : Rates) :=
  ∀ q : r.Request (w.firstBase h hf) (w.firstTable h hf), q.val.Reply

def FirstTrace (f : w.FirstReplies h hf r) (xs : w.Items) : Prop :=
  let D := T.expand (w.firstBase h hf) (w.firstTable h hf)
  (∀ q ∈ D.requests f, q.val.Good w.p (f q)) ∧ xs.Perm (w.ambient (D.run f))

def firstCharge (f : w.FirstReplies h hf r) : ℕ :=
  let R := w.firstBase h hf
  (T.expand R (w.firstTable h hf)).totalCost f (fun q => (q.val.solve R S r.operation).tree.cost)

theorem firstTrace_correct (ht : T.Correct)
    {f : w.FirstReplies h hf r} {xs : w.Items} (tr : w.FirstTrace h hf T f xs) :
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p := by
  have ha := w.first_correct h hf (ht (w.firstBase h hf) (w.firstTable h hf) f tr.1)
  have he : listGroup xs =
      listGroup (w.ambient ((T.expand (w.firstBase h hf) (w.firstTable h hf)).run f)) :=
    congrArg Subgroup.closure (Set.ext fun _ => tr.2.mem_iff)
  exact ⟨he.trans ha.1, tr.2.length_eq.trans_le ha.2⟩

theorem firstCharge_bound (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced)
    (f : w.FirstReplies h hf r) :
    w.firstCharge h hf T S f ≤
      Budget 1 (r.firstWork p).param (4 * (r.firstWork p).size) w.encode.length d := by
  apply w.first_budget h hf (r := r) (p := p)
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    (T.mixed R t hd ht f) _ (shortWork p r.operation)
    fun q _ => q.val.solve_cost R S r.operation hd hc hp

def firstReplies (r : Rates) : w.FirstReplies h hf r :=
  fun q => (q.val.solve (w.firstBase h hf) S r.operation).answer

theorem firstRun_trace (hc : S.Correct) :
    w.FirstTrace h hf T (w.firstReplies h hf S r) (w.ambient (w.firstRun h hf T S).answer) := by
  refine ⟨fun q _ => q.val.solve_correct _ S r.operation hc, ?_⟩
  rw [firstRun, Reduction.solve, Batch.execute_answer]
  exact List.Perm.refl _

theorem firstRun_charge :
    w.firstCharge h hf T S (w.firstReplies h hf S r) = (w.firstRun h hf T S).tree.cost := by
  rw [firstRun, Reduction.solve, Batch.execute_cost]
  rfl

end GI.Graph.Payload
