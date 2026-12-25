module

public import GIReduce.Table.Fixed.Prefix.ExactLower
public import GIReduce.Table.Fixed.Prefix.LayerFrames

@[expose] public section

/-!
# The graph strategy with an exact structural continuation

Both ordinary entry points produce exact top presentations. After
the previous matching exits, the remaining structural algorithm
therefore receives a permutation representation of the actual top.
-/

namespace GI

open GI.Faithful GI.Tables
open Ordinary.Matching

namespace Faithful.Ordinary.Exact

variable {c : Rules} {d a b e : ℕ} (hd : 5 ≤ d) (M : Solver c d)
    (V : Inflated.AffineSolver d c.index)

def services (a b e : ℕ) : Window.Services (c.parameters e) d a b where
  cut := M.first e hd
  ordinary := M.second e
  affine := V

theorem services_correct (hc : M.Correct) : (services hd M V a b e).Correct where
  cut := M.first_correct e hd hc
  ordinary := M.second_correct e hc

theorem services_priced (hp : M.Priced) (hv : V.Priced b) :
    (services hd M V a b e).Priced where
  cut := M.first_priced e hd hp
  ordinary := M.second_priced e hp
  affine := hv

end Faithful.Ordinary.Exact


section

variable (c : Ordinary.Rules) (r : Rates) (multiplicity a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d, 5 ≤ d → Ordinary.Exact.Solver c d)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

def strategyOfExactSolvers : Graph.Strategy :=
  strategyOfStructural (c.parameters r.operation) r multiplicity a b k aut price
    (fun d hd => Ordinary.Exact.services hd (ordinary d hd) (affine d hd) a b r.operation)
    (fun d hd => Ordinary.Exact.services_correct hd _ _ (correct d hd))
    (fun d hd => Ordinary.Exact.services_priced hd _ _ (priced d hd) (bounded d hd))

end

variable (c : Ordinary.Rules) (r : Rates) (multiplicity a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Structural c d hd (aut d hd).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

private theorem linear_index (q : Ordinary.Rules) (e : ℕ) : q.index = (q.withLinear e).index := rfl

theorem indexOfExactFrames (c : Ordinary.Rules) (r : Rates) (a b : ℕ) :
    c.index = ((rules c r a b).withLinear r.operation).index :=
  (same_index c r a b).trans (linear_index (rules c r a b) r.operation)

def strategyOfExactFrames : Graph.Strategy :=
  strategyOfExactSolvers ((rules c r a b).withLinear r.operation)
    r multiplicity a b k aut price
    (fun d hd =>
      Ordinary.Exact.Structural.lower r hd (aut d hd) (ordinary d hd) (affine d hd) (bounded d hd))
    (fun d hd => Ordinary.Exact.Structural.lower_correct r hd (aut d hd) _ _ _ (correct d hd))
    (fun d hd => Ordinary.Exact.Structural.lower_priced r hd (aut d hd) _ _ _ (priced d hd))
    (fun d hd => Ordinary.Layers.reindex (indexOfExactFrames c r a b) (affine d hd))
    (fun d hd => Ordinary.Layers.reindex_priced _ (bounded d hd))

theorem payload_of_exactFrames :
    ∃ (exponent : ℕ) (hp : Window.Bridge.algorithm.Priced exponent),
    let M := strategyOfExactFrames c r multiplicity a b exponent aut hp
      ordinary correct priced affine bounded
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  obtain ⟨exponent,hp⟩ := Window.Bridge.priced
  refine ⟨exponent,hp,?_⟩
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI

