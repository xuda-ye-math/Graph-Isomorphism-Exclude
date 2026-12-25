module

public import GIReduce.Table.Fixed.Joint.Graph
public import GIReduce.Table.Fixed.Estimates.Orbits.Price

@[expose] public section

/-!
# Affine orbit scanning and joint-image merges

The candidate list is computed from the affine orbit decomposition.
Only its coverage uses the simple component bound. The original
search, label construction and faithful intersection prices do not
include the cost of computing or testing this list.
-/

namespace GI.Tables.Fixed.Joint

open GI.Bound

theorem Builder.ready_widen {d k : ℕ} {r : Rates} {D : Builder d k} (a : Monomial)
    (hp : D.Ready r) : D.Ready (supplement r a) := by
  intro H _ s x N hw hn hs hx hf
  obtain ⟨z,hz,he,ha,hc⟩ := hp x N hw hn hs hx hf
  have h₂ := le_trans (by decide : 2 ≤ 16) hn
  have hl := (Nat.le_add_right _ _).trans
    (Monomial.plus_eval r.localPrice.work a (Scales.mk d).P_pos h₂)
  exact ⟨z,hz,he,ha.trans hl,hc.trans hl⟩

end GI.Tables.Fixed.Joint

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Joint GI.Tables.Fixed.Represented

variable (p : Parameters) (r : Rates) (multiplicity k c : ℕ)
    (hk : 14 + 3*c ≤ k + 4)
    (bound : ∀ d, 5 ≤ d → Simple.ComponentBound.{0} d (Scales.mk d).P c)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (builder : ∀ d, 5 ≤ d → Builder d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (ready : ∀ d hd, (builder d hd).Ready r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfAffineScan : Graph.Strategy :=
  strategyOfJoint p (Fixed.supplement r (AffineScan.extra r)) multiplicity k (max 2 c) search
    (fun d hd => AffineScan.enumeration r hk (bound d hd)) builder services
    (fun d hd => Fixed.Search.priced_widen _ (searchPriced d hd))
    (fun d hd => AffineScan.priced r hk (bound d hd))
    (fun d hd => Builder.ready_widen _ (ready d hd)) serviceCorrect servicePriced

theorem payload_of_affine_scan :
    let M := strategyOfAffineScan p r multiplicity k c hk bound search builder services
      searchPriced ready serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
