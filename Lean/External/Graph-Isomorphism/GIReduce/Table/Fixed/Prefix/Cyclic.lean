module

public import GIReduce.Table.Fixed.Prefix.Graph
public import GIReduce.Bound.Cyclic.Services

@[expose] public section

/-!
# Graph strategy with the radical solver and power-quotient comparisons

The projection service only handles questions for which the index of
the supplied cyclic normal subgroup exceeds F N. The executable
comparisons precede the residual call and do not enlarge any request.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (services : ∀ d, 5 ≤ d → ResidualServices p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfPowers : Graph.Strategy :=
  strategyOfRadical (p.withPowers r.operation) r multiplicity a aut
    (fun d hd => (services d hd).remaining r.operation)
    (fun d hd => (services d hd).correct (serviceCorrect d hd))
    (fun d hd => (services d hd).priced (servicePriced d hd))

theorem payload_of_powers :
    let M := strategyOfPowers p r multiplicity a aut services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
