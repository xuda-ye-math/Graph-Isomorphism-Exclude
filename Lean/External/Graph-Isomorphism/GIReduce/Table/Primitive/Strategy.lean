module

public import GIReduce.Table.Primitive.Reduction
public import GIReduce.Graph.Strategy

@[expose] public section

/-!
# A graph strategy from the remaining primitive and intersection services

The multiplicity parameter controls the elementary fiber attempt. The
separate image exponent controls the enumeration within primitive blocks.
Both parameters are fixed before the degree bound or input is supplied.
-/

namespace GI

open GI.Faithful GI.Tables

def strategyOfPrimitive (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (primitive : ∀ d, 5 ≤ d → PrimitiveService r d imageExponent)
    (services : ∀ d, 5 ≤ d → Services p d)
    (primitiveCorrect : ∀ d hd, (primitive d hd).Correct)
    (primitivePriced : ∀ d hd, (primitive d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced) : Graph.Strategy where
  params := p
  rates := PrimitiveCost.rates r imageExponent
  multiplicity := multiplicity
  tables d hd := (primitive d hd).reduction (by omega)
  services := services
  tableCorrect d hd := (primitive d hd).reduction_correct _ (primitiveCorrect d hd)
  tablePrice d hd := (primitive d hd).reduction_priced _ (primitivePriced d hd)
  serviceCorrect := serviceCorrect
  servicePrice := servicePriced

theorem payload_of_primitive (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (primitive : ∀ d, 5 ≤ d → PrimitiveService r d imageExponent)
    (services : ∀ d, 5 ≤ d → Services p d)
    (primitiveCorrect : ∀ d hd, (primitive d hd).Correct)
    (primitivePriced : ∀ d hd, (primitive d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced) :
    let M := strategyOfPrimitive p r multiplicity imageExponent primitive services
      primitiveCorrect primitivePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
