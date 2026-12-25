module

public import GIReduce.Table.Fixed.Joint.Large
public import GIReduce.Table.Fixed.Represented.Candidates

@[expose] public section

/-!
# A graph strategy with group-only table assumptions

The structural inputs to table solving are one element in certain
large perfect sections, a covering list of affine actions, and the
label action and active points for a short nonabelian power. None
receives row constraints or a matching query. The ordinary faithful
intersection services are unchanged.
-/

namespace GI.Tables.Fixed.Joint

open GI.Bound GI.Tables.PrimitiveCost

variable {d k c : ℕ} {r : Rates}

theorem price_le {N : ℕ} (r : Rates) (d : ℕ) (h : 16 ≤ N) :
    r.localPrice.work.eval (Scales.mk d).P N ≤
      (Builder.rates r).localPrice.work.eval (Scales.mk d).P N := by
  have h₂ := le_trans (by decide : 2 ≤ 16) h
  have hp := (Scales.mk d).P_pos
  simp only [Builder.rates,Builder.prices,power_eval]
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  apply le_trans _ (Nat.le_self_pow (by omega) _)
  apply le_trans _ ((Nat.le_add_right _ _).trans
    (Monomial.plus_eval (scale r 0) r.auxiliary hp h₂))
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (by simp only [scale]; omega))
    (Nat.pow_le_pow_right (by omega) (by simp only [scale]; omega))

theorem search_priced {I : Search d k} (hp : I.Priced r) : I.Priced (Builder.rates r) :=
  fun x B U h => (hp x B U h).trans (price_le r d x.min_size)

theorem candidates_priced {E : Represented.Enumeration d k c} (hp : E.Priced r) :
    E.Priced (Builder.rates r) :=
  fun x F h => (hp x F h).trans (price_le r d x.min_size)

end GI.Tables.Fixed.Joint

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Joint

variable (p : Parameters) (r : Rates) (multiplicity k c : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (enumerate : ∀ d, 5 ≤ d → Fixed.Represented.Enumeration d k c)
    (builder : ∀ d, 5 ≤ d → Builder d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (enumerationPriced : ∀ d hd, (enumerate d hd).Priced r)
    (ready : ∀ d hd, (builder d hd).Ready r)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfJoint : Graph.Strategy :=
  strategyOfCandidates p (Builder.rates r) multiplicity k c search enumerate
    (fun d hd => (builder d hd).large r (by omega)) services
    (fun d hd => search_priced (searchPriced d hd))
    (fun d hd => candidates_priced (enumerationPriced d hd))
    (fun d hd => (builder d hd).large_correct _ _)
    (fun d hd => (builder d hd).large_priced _ _ (ready d hd)) serviceCorrect servicePriced

theorem payload_of_joint :
    let M := strategyOfJoint p r multiplicity k c search enumerate builder services
      searchPriced enumerationPriced ready serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
