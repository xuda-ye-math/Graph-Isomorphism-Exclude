module

public import GIReduce.Table.Fixed.Joint.Affine

@[expose] public section

/-!
# Affine coverage from small nonclassical presentations

For the affine estimates, alternating and projective special linear
groups are already covered. For the other simple groups a uniform
generator bound and an order bound in P suffice.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Joint

variable (p : Parameters) (r : Rates) (multiplicity k a b : ℕ)
    (hk : 14 + 3 * (26 + b + a * b) ≤ k + 4)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (builder : ∀ d, 5 ≤ d → Builder d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (ready : ∀ d hd, (builder d hd).Ready r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfSmallPresentations : Graph.Strategy :=
  strategyOfAffineScan p r multiplicity k (26 + b + a * b) hk
    (fun d hd => (small d hd).componentBound (Scales.mk d).P_pos)
    search builder services searchPriced ready serviceCorrect servicePriced

theorem payload_of_small_presentations :
    let M := strategyOfSmallPresentations p r multiplicity k a b hk small search builder services
      searchPriced ready serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
