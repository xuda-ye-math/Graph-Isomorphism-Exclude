module

public import GIReduce.Table.Fixed.Merge.Price
public import GIReduce.Table.Fixed.Split.Graph

@[expose] public section

/-!
# A graph strategy from the remaining large nonabelian case

The input rates can be shared by the one-element search and the large
nonabelian merge. Lowering the latter to the general merge automatically
charges both the short orbit and the small-image alternatives.
-/

namespace GI.Tables.Fixed

open GI.Bound GI.Tables.PrimitiveCost

theorem Search.priced_large {d k : ℕ} {I : Search d k} {r : Rates}
    (hp : I.Priced r) : I.Priced (Large.rates r k) := by
  intro x B U h
  have hn := x.min_size
  apply le_trans (hp x B U h)
  change _ ≤ (power (scale r k) 68).eval (Scales.mk d).P x.N
  rw [power_eval]
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by simp only [scale]; omega))
    (Nat.pow_le_pow_right (by omega) (by simp only [scale]; omega))

end GI.Tables.Fixed

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d imageExponent)
    (large : ∀ d, 5 ≤ d → Fixed.Large r d imageExponent)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (linear : Linear.AbelianBound.{0} 3)
    (largeCorrect : ∀ d hd, (large d hd).Correct)
    (largePriced : ∀ d hd, (large d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfLarge : Graph.Strategy :=
  strategyOfSearch p (Fixed.Large.rates r imageExponent) multiplicity imageExponent
    search (fun d hd => (large d hd).merge (by omega)) services
    (fun d hd => Fixed.Search.priced_large (searchPriced d hd)) linear
    (fun d hd => (large d hd).merge_correct _ (largeCorrect d hd))
    (fun d hd => (large d hd).merge_priced _ (largePriced d hd))
    serviceCorrect servicePriced

theorem payload_of_large :
    let M := strategyOfLarge p r multiplicity imageExponent search large services
      searchPriced linear largeCorrect largePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
