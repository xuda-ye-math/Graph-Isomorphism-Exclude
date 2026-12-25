module

public import GIReduce.Table.Fixed.Prefix.LinearFrames
public import GIReduce.Bound.Ordinary.Layers.Specialize

@[expose] public section

/-!
# Product frames after all bounded affine and narrow perfect layers

The small-index affine solver serves a second purpose inside
ordinary layer descent. Each narrow perfect layer uses one faithful
request. The remaining ordinary solver receives a concrete witness
of the failed section and both failures of the upper size test.
-/

namespace GI

open GI.Faithful GI.Tables

namespace Faithful.Ordinary.Layers

def reindex {d i k : ℕ} (h : i = k) (s : Inflated.AffineSolver d i) :
    Inflated.AffineSolver d k := h ▸ s

theorem reindex_priced {d i k b : ℕ} (h : i = k) {s : Inflated.AffineSolver d i}
    (hs : s.Priced b) : (reindex h s).Priced b := by
  subst k
  exact hs

theorem same_index (c : Rules) (a b e : ℕ) : c.index = (c.withLayers a b e).index := by
  rw [Rules.withLayers,Rules.enlarged]

end Faithful.Ordinary.Layers

open Ordinary.Layers

variable (c : Ordinary.Rules) (r : Rates) (multiplicity a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Layers.Residual c d hd)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

def strategyOfLayerFrames : Graph.Strategy :=
  strategyOfLinearFrames (c.withLayers a b r.operation) r multiplicity a b k aut price
    (fun d hd => (ordinary d hd).lower r.operation (aut d hd).order (affine d hd) (bounded d hd))
    (fun d hd => (ordinary d hd).lower_correct r.operation _ _ _ (correct d hd))
    (fun d hd => (ordinary d hd).lower_priced r.operation _ _ _ (priced d hd))
    (fun d hd => reindex (same_index c a b r.operation) (affine d hd))
    (fun d hd => reindex_priced _ (bounded d hd))

theorem payload_of_layerFrames :
    ∃ (exponent : ℕ) (hp : Window.Bridge.algorithm.Priced exponent),
    let M := strategyOfLayerFrames c r multiplicity a b exponent aut hp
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
