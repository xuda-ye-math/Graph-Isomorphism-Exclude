module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Simulation
public import Isomorphism.ExactFrames

@[expose] public section

/-!
# From exact structural frames to one faithful table per request

Only the table and intersection families of the exact-frame strategy
enter this reduction. The preliminary search cutoff disappears. The two
graph actions remain paired throughout the return of the generators.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Structural c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

def firstFramePlans : Graph.FirstPlans :=
  (exactFrameStrategy c r 0 h ordinary correct priced).first

theorem firstFramePlans_eq (k : ℕ) :
    (exactFrameStrategy c r k h ordinary correct priced).first =
      firstFramePlans c r h ordinary correct priced := rfl

theorem first_frame_payload :
    let M := firstFramePlans c r h ordinary correct priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (hf : w.FaithfulFirst),
      let y := M.run hd w hg hf
      listGroup (w.ambient y.answer) = w.answer ∧
      (w.ambient y.answer).length ≤ w.p * w.p ∧
      y.tree.cost ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d :=
  fun _ hd w hg hf =>
    (exactFrameStrategy c r 0 h ordinary correct priced).first_result hd w hg hf

theorem main_of_models_and_firstTable {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Graph.FirstPlans.Simulation ctx (firstFramePlans c r h ordinary correct priced)) :
    UniformGI :=
  main_of_first_table controller (exactFrameStrategy c r 0 h ordinary correct priced) sim

end GI
