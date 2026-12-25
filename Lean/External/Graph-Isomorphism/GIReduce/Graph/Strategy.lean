module

public import GIReduce.Graph.Compress
public import GIReduce.Table.Fibers.Hybrid

@[expose] public section

/-!
# A finite strategy for the paired stabilizer problem

The preliminary orbit scan is an unconditional procedure. Structural
parameters are used only on overflow. The final compression uses the
faithful first action to return at most the square of its degree in
generators. Its implementation cost belongs to the simulation step.
-/

namespace GI.Graph

open Faithful Tables

structure Strategy where
  params : Parameters
  rates : Rates
  multiplicity : ℕ
  tables : ∀ d, 5 ≤ d → Reduction rates d
  services : ∀ d, 5 ≤ d → Services params d
  tableCorrect : ∀ d hd, (tables d hd).Correct
  tablePrice : ∀ d hd, (tables d hd).Priced
  serviceCorrect : ∀ d hd, (services d hd).Correct
  servicePrice : ∀ d hd, (services d hd).Priced

namespace Strategy

variable (M : Strategy) {d : ℕ} (hd : 5 ≤ d) (w : Payload)
    (h : GammaHat d (listGroup w.body.1))

def work := Payload.hybridWork M.params M.rates M.multiplicity

def raw (hd : 5 ≤ d) (h : GammaHat d (listGroup w.body.1)) : w.Items × ℕ :=
  w.hybrid h (M.tables d hd) (M.services d hd) M.multiplicity

def reply (hd : 5 ≤ d) (h : GammaHat d (listGroup w.body.1)) : w.Items :=
  w.compress (M.raw w hd h).1

theorem correct (hf : w.FaithfulFirst) :
    listGroup (M.reply w hd h) = w.answer ∧ (M.reply w hd h).length ≤ w.p * w.p :=
  w.compress_answer hf _ (w.hybrid_exact h _ _ M.multiplicity
    (M.tableCorrect d hd) (M.serviceCorrect d hd)).1

theorem price :
    (M.raw w hd h).2 ≤ Budget 1 M.work.param (4*M.work.size) w.encode.length d :=
  w.hybrid_budget h _ _ M.multiplicity hd (M.tablePrice d hd) (M.serviceCorrect d hd)
    (M.servicePrice d hd)

end Strategy

namespace Payload

variable (w : Payload) {k : ℕ}

/-- A successful attempt carries a fully compressed answer even if the
group is outside the bounded composition-factor class. -/
def attempt (d k : ℕ) : Option w.Items := (w.bounded d k).map w.compress

theorem attempt_correct (d : ℕ) (hf : w.FaithfulFirst)
    {xs : w.Items} (he : w.attempt d k = some xs) :
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p := by
  obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp he
  exact w.compress_answer hf _ (w.bounded_spec hy).1

theorem small_multiplicity (d : ℕ) (hf : w.FaithfulFirst) (hm : w.Multiplicity (k+1)) :
    ∃ xs, w.attempt d k = some xs ∧ listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p := by
  obtain ⟨ys, hy⟩ := w.bounded_success (w.binomial_of_multiplicity d hm)
  exact ⟨_, congrArg (Option.map w.compress) hy,
    w.compress_answer hf _ (w.bounded_spec hy).1⟩

end Payload
end GI.Graph
