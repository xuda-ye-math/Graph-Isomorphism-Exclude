module

public import GIReduce.Table.Fixed.Joint.Small
public import GIReduce.Table.Fixed.Joint.Locator

@[expose] public section

/-!
# Payloads using coordinates of nonabelian chief factors

Both the normal search and the coordinate algorithm receive group
data only. No hypothesis concerns a cell transporter, a label set,
the extension, or the behavior of the table algorithms.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Joint

variable (p : Parameters) (r : Rates) (multiplicity k a b : ℕ)
    (hk : 14 + 3 * (26 + b + a * b) ≤ k + 4)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (locate : ∀ d, 5 ≤ d → Locator d a b)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (locatePriced : ∀ d hd, (locate d hd).Priced r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfCoordinates : Graph.Strategy :=
  let e := Simple.sparseExponent a b + 1
  strategyOfSmallPresentations p (Locator.rates r e) multiplicity k a b hk small search
    (fun d hd => (locate d hd).builder r hd (small d hd) k) services
    (fun d hd => Fixed.Search.priced_widen (Locator.preparation r e)
      (Fixed.Search.priced_widen (areaCap e) (searchPriced d hd)))
    (fun d hd => (locate d hd).ready r hd (small d hd) (locatePriced d hd))
    serviceCorrect servicePriced

theorem payload_of_coordinates :
    let M := strategyOfCoordinates p r multiplicity k a b hk small search locate services
      searchPriced locatePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
