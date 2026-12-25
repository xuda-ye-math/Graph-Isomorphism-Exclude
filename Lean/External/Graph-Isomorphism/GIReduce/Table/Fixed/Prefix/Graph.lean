module

public import GIReduce.Table.Fixed.Prefix.Service
public import GIReduce.Bound.Small.Services

@[expose] public section

/-!
# A graph strategy from an exceptional automorphism-order bound

The sole simple-group assumption here is the automorphism bound for
simple perfect sections outside the covered families. No generating
rank, abelian mass or primitive order hypothesis remains in this
strategy. Its intersection parameters and remaining large-instance
services are explicit.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (services : ∀ d, 5 ≤ d → Remaining p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfRadical : Graph.Strategy :=
  strategyOfPrimitive (p.withTests r.operation) (Fixed.Prefix.finalRates r a) multiplicity 10
    (fun d hd => Fixed.Prefix.service r hd (aut d hd))
    (fun d hd => (services d hd).extend r.operation)
    (fun d hd => Fixed.Prefix.service_correct r hd (aut d hd))
    (fun d hd => Fixed.Prefix.service_priced r hd (aut d hd))
    (fun d hd => (services d hd).correct (serviceCorrect d hd))
    (fun d hd => (services d hd).priced hd (servicePriced d hd))

theorem payload_of_radical :
    let M := strategyOfRadical p r multiplicity a aut services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
