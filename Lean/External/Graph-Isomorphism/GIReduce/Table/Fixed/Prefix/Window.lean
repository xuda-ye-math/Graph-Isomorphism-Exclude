module

public import GIReduce.Table.Fixed.Prefix.Inflation
public import GIReduce.Bound.Window.Services

@[expose] public section

/-!
# A graph strategy using a single binary string algorithm

The same binary algorithm resolves the stopping cases of the
faithful recursion and the diagonal on each perfect layer.
Its domain is the square of the current faithful degree.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a b c : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (L : Window.Solver) (hc : L.Correct) (hp : L.Priced c)
    (services : ∀ d, 5 ≤ d → Window.Services p d a b)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfWindow : Graph.Strategy :=
  strategyOfInflation (Window.parameters p a c r.operation) r multiplicity a b aut
    (fun d hd => (services d hd).lower L c r.operation)
    (fun d hd => (services d hd).correct L (serviceCorrect d hd) hc)
    (fun d hd => (services d hd).priced L hd (servicePriced d hd) hp)

theorem payload_of_window :
    let M := strategyOfWindow p r multiplicity a b c aut L hc hp services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
