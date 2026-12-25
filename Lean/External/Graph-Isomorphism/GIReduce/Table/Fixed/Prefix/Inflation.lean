module

public import GIReduce.Table.Fixed.Prefix.Ordinary
public import GIReduce.Bound.Inflation.Reduction

@[expose] public section

/-!
# Graph strategy without a projection service

The remaining algorithmic services are the two structural reductions,
bounded affine transport and small-degree direct intersection. The
direct degree exponent is enlarged uniformly. Perfect normal sections
use only the order part of the automorphism bound.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a b : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (services : ∀ d, 5 ≤ d → Inflated.Services p d a b)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfInflation : Graph.Strategy :=
  strategyOfOrdinary (Inflated.parameters p a b r.operation) r multiplicity a aut
    (fun d hd => Inflated.Services.lower services serviceCorrect servicePriced hd
      (aut d hd).order r.operation)
    (fun d hd => Inflated.Services.lower_correct services serviceCorrect servicePriced hd
      (aut d hd).order r.operation)
    (fun d hd => Inflated.Services.lower_priced services serviceCorrect servicePriced hd
      (aut d hd).order r.operation)

theorem payload_of_inflation :
    let M := strategyOfInflation p r multiplicity a b aut services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
