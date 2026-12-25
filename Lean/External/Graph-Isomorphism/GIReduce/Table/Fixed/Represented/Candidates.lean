module

public import GIReduce.Table.Fixed.Represented.Graph
public import GIReduce.Table.Fixed.Represented.Test

@[expose] public section

/-!
# A graph strategy from an unfiltered list of actions

The group algorithm constructing the candidates, the normal section
search, and the large nonabelian merge can all use the same price
parameters. The local order tests are charged separately.
-/

namespace GI.Tables.Fixed

open GI.Bound

variable {d k : ℕ} {r : Rates}

theorem Search.priced_widen {I : Search d k} (a : Monomial) (hp : I.Priced r) :
    I.Priced (supplement r a) := by
  intro x B U h
  have hn := le_trans (by decide : 2 ≤ 16) x.min_size
  exact (hp x B U h).trans ((Nat.le_add_right _ _).trans
    (Monomial.plus_eval r.localPrice.work a (Scales.mk d).P_pos hn))

def Large.widen (M : Large r d k) (a : Monomial) : Large (supplement r a) d k where
  call := @M.call

theorem Large.correct_widen (M : Large r d k) (a : Monomial) (hc : M.Correct) :
    (M.widen a).Correct := hc

theorem Large.priced_widen (M : Large r d k) (a : Monomial) (hp : M.Priced) :
    (M.widen a).Priced := by
  intro G H _ _ s R S t x hw f hn hs hc
  have he := hp S t x hw f hn hs hc
  have h := le_trans (by decide : 2 ≤ 16) (t.min_measure R)
  have hh := Monomial.plus_eval r.localPrice.work a (Scales.mk d).P_pos h
  exact Charges.raise he ((Nat.le_add_right _ _).trans hh) le_rfl le_rfl

end GI.Tables.Fixed

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Represented

variable (p : Parameters) (r : Rates) (multiplicity k c : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (enumerate : ∀ d, 5 ≤ d → Enumeration d k c)
    (large : ∀ d, 5 ≤ d → Fixed.Large r d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (enumerationPriced : ∀ d hd, (enumerate d hd).Priced r)
    (largeCorrect : ∀ d hd, (large d hd).Correct)
    (largePriced : ∀ d hd, (large d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfCandidates : Graph.Strategy :=
  strategyOfRepresented p (Enumeration.rates r c) multiplicity k c search
    (fun d hd => (enumerate d hd).chooser r)
    (fun d hd => (large d hd).widen (Enumeration.extra r c)) services
    (fun d hd => Fixed.Search.priced_widen _ (searchPriced d hd))
    (fun d hd => (enumerate d hd).chooser_priced (enumerationPriced d hd))
    (fun d hd => (large d hd).correct_widen _ (largeCorrect d hd))
    (fun d hd => (large d hd).priced_widen _ (largePriced d hd)) serviceCorrect servicePriced

theorem payload_of_candidates :
    let M := strategyOfCandidates p r multiplicity k c search enumerate large services
      searchPriced enumerationPriced largeCorrect largePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
