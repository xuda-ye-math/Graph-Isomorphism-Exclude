module

public import GIReduce.Table.Fixed.Coordinates.Locator
public import GIReduce.Table.Fixed.Joint.Strategy

@[expose] public section

/-!
# Graph strategy with a three-cycle search for large simple factors

The chief coordinate construction requires a single element with
three-cycle image in a quotient known to be alternating. All other
coordinates, including the factor permutations and the label sets,
are computed internally from the group generators.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Joint GI.Tables.Fixed.Recognition

variable (p : Parameters) (r : Rates) (multiplicity k a b : ℕ)
    (hk : 14 + 3 * (26 + b + a * b) ≤ k + 4)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (finder : ∀ d, 5 ≤ d → Finder d)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (finderPriced : ∀ d hd, (finder d hd).Priced r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfThreeCycles : Graph.Strategy :=
  strategyOfCoordinates p (CoordinateCost.rates r a b) multiplicity k a b hk small search
    (fun d hd => CoordinateCost.locate r hd (small d hd) (finder d hd)) services
    (fun d hd => Fixed.Search.priced_widen (CoordinateCost.cost r a b) (searchPriced d hd))
    (fun d hd => CoordinateCost.priced r hd (small d hd) (finder d hd) (finderPriced d hd))
    serviceCorrect servicePriced

theorem payload_of_three_cycles :
    let M := strategyOfThreeCycles p r multiplicity k a b hk small search finder services
      searchPriced finderPriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
