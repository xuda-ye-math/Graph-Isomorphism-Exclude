module

public import GIReduce.Table.Fixed.Represented.Cost
public import GIReduce.Table.Fixed.Merge.Graph

@[expose] public section

/-!
# A graph strategy permitting large affine abelian products

A group-only chooser can supply a faithful clustered action on inputs
where the cheap series traversal is unavailable. No outer-automorphism
bound enters this strategy. Large perfect sections still require the
one-element search, and large nonabelian orbits still require a merge.
-/

namespace GI.Tables.Fixed.Represented

open GI.Bound GI.Tables.PrimitiveCost

variable {d k c : ℕ} {r : Rates} (I : Search d k) (C : Chooser d k c)
    (L : Large r d k) (hd : 1 ≤ d)

theorem Chooser.priced_large (hp : C.Priced r) : C.Priced (Large.rates r k) := by
  intro x F h
  have hn := x.min_size
  apply le_trans (hp x F h)
  change _ ≤ (power (PrimitiveCost.scale r k) 68).eval (Scales.mk d).P x.N
  rw [power_eval]
  apply le_trans _ (Nat.le_self_pow (by decide) _)
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (by simp only [PrimitiveCost.scale]; omega))
    (Nat.pow_le_pow_right (by omega) (by simp only [PrimitiveCost.scale]; omega))

def finalRates (r : Rates) (k c : ℕ) := rates (Large.rates r k) k c

def service : PrimitiveService (finalRates r k c) d k :=
  primitive I C (L.merge hd) hd

theorem service_correct (hl : L.Correct) : (service I C L hd).Correct :=
  primitive_correct I C _ hd (L.merge_correct hd hl)

theorem service_priced (hi : I.Priced r) (hp : C.Priced r) (hl : L.Priced) :
    (service I C L hd).Priced :=
  primitive_priced I C _ hd (Search.priced_large hi) (C.priced_large hp) (L.merge_priced hd hl)

end GI.Tables.Fixed.Represented

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed.Represented

variable (p : Parameters) (r : Rates) (multiplicity k c : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (choose : ∀ d, 5 ≤ d → Chooser d k c)
    (large : ∀ d, 5 ≤ d → Fixed.Large r d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (choicePriced : ∀ d hd, (choose d hd).Priced r)
    (largeCorrect : ∀ d hd, (large d hd).Correct)
    (largePriced : ∀ d hd, (large d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfRepresented : Graph.Strategy :=
  strategyOfPrimitive p (finalRates r k c) multiplicity k
    (fun d hd => service (search d hd) (choose d hd) (large d hd) (by omega)) services
    (fun d hd => service_correct _ _ _ _ (largeCorrect d hd))
    (fun d hd => service_priced _ _ _ _ (searchPriced d hd) (choicePriced d hd)
      (largePriced d hd)) serviceCorrect servicePriced

theorem payload_of_represented :
    let M := strategyOfRepresented p r multiplicity k c search choose large services
      searchPriced choicePriced largeCorrect largePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
