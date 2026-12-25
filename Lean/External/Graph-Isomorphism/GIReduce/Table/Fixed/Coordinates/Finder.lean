module

public import GIReduce.Table.Fixed.Coordinates.Strategy
public import GIReduce.Table.Fixed.Estimates.Search.Price

@[expose] public section

/-!
# Three-cycle search as the only remaining table algorithm

The verified search for simple subnormal elements supplies both the
normal splitter and the starting factor in the coordinate computation.
The same search price is sufficient for both uses.
-/

namespace GI.Tables.Fixed

open GI.Bound GI.Tables.Fixed.Recognition

theorem Joint.CoordinateCost.atom_covers (r : Rates) (s : ℕ) :
    AtomSearch.units s * (max 16 (s + 1)) ^ r.operation ≤ atom r s := by
  rw [atom,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (AtomSearch.units_bound (le_max_left _ _)
    ((Nat.le_succ _).trans (le_max_right _ _)))

theorem Recognition.Finder.priced_widen {d : ℕ} {r : Rates} {D : Finder d}
    (e : Monomial) (h : D.Priced r) : D.Priced (supplement r e) := by
  intro A T _ _ s z N hn hs
  exact (h z N hn hs).trans ((Nat.le_add_right _ _).trans
    (Monomial.plus_eval r.localPrice.work e (Scales.mk d).P_pos (by omega)))

end GI.Tables.Fixed

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition

variable (p : Parameters) (r : Rates) (multiplicity k a b : ℕ)
    (hk : 14 + 3 * (26 + b + a * b) ≤ k + 4)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (finder : ∀ d, 5 ≤ d → Finder d)
    (services : ∀ d, 5 ≤ d → Services p d)
    (finderPriced : ∀ d hd, (finder d hd).Priced r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfFinder : Graph.Strategy :=
  strategyOfThreeCycles p (supplement r (AtomSearch.extra r)) multiplicity k a b hk small
    (fun d _ => AtomSearch.search r d k) finder services (fun _ _ => AtomSearch.priced r)
    (fun d hd => Finder.priced_widen _ (finderPriced d hd)) serviceCorrect servicePriced

theorem payload_of_finder :
    let M := strategyOfFinder p r multiplicity k a b hk small finder services
      finderPriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
