module

public import GIReduce.Table.Fixed.Prefix.Frames
public import GIReduce.Bound.Ordinary.Linear.Residual

@[expose] public section

/-!
# Product frames after the solvable and affordable layer exits

Each ordinary invocation first tries the unconditional algorithms.
The residual solver is needed only after the explicit failures in
`Frame.Hard`. The affine input retains the original index exponent.
-/

namespace GI

open GI.Faithful GI.Tables

variable (c : Ordinary.Rules) (r : Rates) (multiplicity a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Residual c d hd)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

def strategyOfLinearFrames : Graph.Strategy :=
  strategyOfFrames (c.withLinear r.operation) r multiplicity a b k aut price
    (fun d hd => (ordinary d hd).lower r.operation)
    (fun d hd => (ordinary d hd).lower_correct r.operation (correct d hd))
    (fun d hd => (ordinary d hd).lower_priced r.operation (priced d hd)) affine bounded

theorem payload_of_linearFrames :
    ∃ (exponent : ℕ) (hp : Window.Bridge.algorithm.Priced exponent),
    let M := strategyOfLinearFrames c r multiplicity a b exponent aut hp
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
