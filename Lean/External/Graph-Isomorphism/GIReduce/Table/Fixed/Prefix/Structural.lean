module

public import GIReduce.Table.Fixed.Prefix.Window
public import GIReduce.Bound.Window.Bridge

@[expose] public section

/-!
# Graph strategy with the direct solver supplied

The same verified full-window program resolves both direct cases.
The existential price exponent is uniform over all degrees and all
parameters. Its witness is needed only to instantiate the price bound.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a b c : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hp : Window.Bridge.algorithm.Priced c)
    (services : ∀ d, 5 ≤ d → Window.Services p d a b)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfStructural : Graph.Strategy :=
  strategyOfWindow p r multiplicity a b c aut Window.Bridge.algorithm
    Window.Bridge.correct hp services serviceCorrect servicePriced

theorem payload_of_structural :
    ∃ (cost : ℕ) (price : Window.Bridge.algorithm.Priced cost),
    let M := strategyOfStructural p r multiplicity a b cost aut price
      services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  obtain ⟨cost,price⟩ := Window.Bridge.priced
  exact ⟨cost,price,payload_of_window p r multiplicity a b cost aut Window.Bridge.algorithm
    Window.Bridge.correct price services serviceCorrect servicePriced⟩

end GI
