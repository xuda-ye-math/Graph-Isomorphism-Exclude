module

public import GIReduce.Table.Fixed.Prefix.LayerFrames
public import GIReduce.Table.Fixed.Prefix.Matching

@[expose] public section

/-!
# Product frames with wide projected matching

The same fixed table service is used both in the graph reduction
and in the ordinary matching steps. The residual handles a wide
perfect layer only after two explicit projection tests have failed.
-/

namespace GI

open GI.Faithful GI.Tables
open Ordinary.Matching

variable (c : Ordinary.Rules) (r : Rates) (multiplicity a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Matching.Residual c d hd (aut d hd).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

def strategyOfMatchingFrames : Graph.Strategy :=
  strategyOfLinearFrames (rules c r a b) r multiplicity a b k aut price
    (fun d hd => reduce r hd (aut d hd) (ordinary d hd) (affine d hd) (bounded d hd))
    (fun d hd => reduce_correct r hd (aut d hd) _ _ _ (correct d hd))
    (fun d hd => reduce_priced r hd (aut d hd) _ _ _ (priced d hd))
    (fun d hd => Ordinary.Layers.reindex (same_index c r a b) (affine d hd))
    (fun d hd => Ordinary.Layers.reindex_priced _ (bounded d hd))

theorem payload_of_matchingFrames :
    ∃ (exponent : ℕ) (hp : Window.Bridge.algorithm.Priced exponent),
    let M := strategyOfMatchingFrames c r multiplicity a b exponent aut hp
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
