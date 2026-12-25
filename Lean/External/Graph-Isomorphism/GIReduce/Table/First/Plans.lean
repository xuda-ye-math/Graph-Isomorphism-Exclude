module

public import GIReduce.Table.First.Trace
public import GIReduce.Graph.Strategy

@[expose] public section

/-!
# The table and intersection plans needed by a graph request

A strategy already carries both families of finite query plans. Selecting
these two families discards the preliminary search cutoff. Their existing
correctness and cost proofs suffice for uniform bounds on the smaller base.
-/

namespace GI.Graph

open GI.Faithful GI.Tables

structure FirstPlans where
  params : Parameters
  rates : Rates
  tables : ∀ d, 5 ≤ d → Reduction rates d
  services : ∀ d, 5 ≤ d → Services params d

def Strategy.first (M : Strategy) : FirstPlans :=
  ⟨M.params, M.rates, M.tables, M.services⟩

namespace FirstPlans

variable (M : FirstPlans) {d : ℕ} (hd : 5 ≤ d) (w : Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

def work := M.rates.firstWork M.params

def run :=
  w.firstRun h hf (M.tables d hd) (M.services d hd)

def trace (f : w.FirstReplies h hf M.rates) (xs : w.Items) :=
  w.FirstTrace h hf (M.tables d hd) f xs

def charge (f : w.FirstReplies h hf M.rates) :=
  w.firstCharge h hf (M.tables d hd) (M.services d hd) f

end FirstPlans

namespace Strategy

variable (M : Strategy) {d : ℕ} (hd : 5 ≤ d) (w : Payload)
    (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

theorem first_result :
    let y := M.first.run hd w h hf
    listGroup (w.ambient y.answer) = w.answer ∧ (w.ambient y.answer).length ≤ w.p * w.p ∧
      y.tree.cost ≤ Budget 1 M.first.work.param (4 * M.first.work.size) w.encode.length d := by
  have hc := w.firstRun_correct h hf _ _ (M.tableCorrect d hd) (M.serviceCorrect d hd)
  exact ⟨hc.1, hc.2, w.firstRun_cost h hf _ _ hd (M.tablePrice d hd)
    (M.serviceCorrect d hd) (M.servicePrice d hd)⟩

theorem first_trace {f : w.FirstReplies h hf M.first.rates} {xs : w.Items}
    (tr : M.first.trace hd w h hf f xs) :
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p :=
  w.firstTrace_correct h hf _ (M.tableCorrect d hd) tr

theorem first_price (f : w.FirstReplies h hf M.first.rates) :
    M.first.charge hd w h hf f ≤
      Budget 1 M.first.work.param (4 * M.first.work.size) w.encode.length d :=
  w.firstCharge_bound h hf _ _ hd (M.tablePrice d hd)
    (M.serviceCorrect d hd) (M.servicePrice d hd) f

end Strategy

end GI.Graph
