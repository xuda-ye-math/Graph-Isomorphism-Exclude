module

public import GIReduce.Table.Fixed.Split.Search
public import GIReduce.Table.Fixed.Split.Strategy
public import GIReduce.Table.Fixed.Estimates.Product

@[expose] public section

/-!
# Graph payloads via the one-element search

The remaining group operations are the search for one element of a
simple subnormal subgroup of a large perfect section and the nonabelian
table merge. The numerical assumption concerns only finite irreducible
prime-field linear groups. The graph query base and faithful pass
services are unchanged.
-/

namespace GI.Tables.Fixed

theorem Affine.of_linear {d k : ℕ} (A : Affine d k) (bound : GI.Linear.AbelianBound.{0} 3) :
    A.AbelianBound :=
  fun x F h => affine_sizes_of_linear bound x (A.series x F h) F.U F.minimal.nontrivial h

end GI.Tables.Fixed

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d imageExponent)
    (merge : ∀ d, 5 ≤ d → Fixed.Merge r d)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (linear : Linear.AbelianBound.{0} 3)
    (mergeCorrect : ∀ d hd, (merge d hd).Correct)
    (mergePriced : ∀ d hd, (merge d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfSearch : Graph.Strategy :=
  strategyOfSplit p (Fixed.Search.rates r imageExponent) multiplicity imageExponent
    (fun d hd => (search d hd).splitter r)
    (fun d hd => (merge d hd).widen (Fixed.SplitWork.cost imageExponent r.operation))
    services (fun d hd => (search d hd).priced r (searchPriced d hd))
    (fun _ _ => Fixed.Affine.of_linear _ linear)
    (fun d hd => (merge d hd).correct_widen _ (mergeCorrect d hd))
    (fun d hd => (merge d hd).priced_widen _ (mergePriced d hd))
    serviceCorrect servicePriced

theorem payload_of_search :
    let M := strategyOfSearch p r multiplicity imageExponent search merge services
      searchPriced linear mergeCorrect mergePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
