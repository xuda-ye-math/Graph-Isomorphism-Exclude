module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Frames
public import GIReduce.Table.Fixed.Prefix.ExactFrames

@[expose] public section

/-!
# Classification and structural continuation on exact frames

The top action used by either initial frame represents its actual
quotient. Consequently the remaining ordinary algorithm may assume
an exact numbered top after all earlier stopping tests have failed.
The controller and the simulation of this particular strategy are
still separate inputs to the bit-level result.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables

variable (c : Ordinary.Rules) (r : Rates) (k : ℕ)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Structural c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

def exactFrameStrategy : Graph.Strategy :=
  strategyOfExactFrames c r k modelExponent (affineExponent c.index) fullCost
    (fun _ _ => h.aut) fullPrice ordinary correct priced
    (fun d _ => modelAffine h d c.index)
    (fun d _ => modelAffine_priced h d c.index)

theorem exact_frame_payload :
    let M := exactFrameStrategy c r k h ordinary correct priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd hg) = w.answer ∧
      (M.reply w hd hg).length ≤ w.p * w.p ∧
      (M.raw w hd hg).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w hg hf
  exact ⟨(M.correct hd w hg hf).1,(M.correct hd w hg hf).2,M.price hd w hg⟩

theorem main_of_models_and_exactFrames {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (exactFrameStrategy c r k h ordinary correct priced)) :
    UniformGI :=
  main_of_services controller _ sim

end GI
