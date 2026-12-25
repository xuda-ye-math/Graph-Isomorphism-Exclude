module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Linked
public import GIReduce.Bound.Ordinary.Canonical.Lower

@[expose] public section

/-!
# Graph assembly with finite registers for ordinary frame lifts

The remaining structural algorithm receives short lists of paired
generators. Each coordinate lift agrees with paired sifting on its
list. The classification assumption, the graph controller and the
single table caller are unchanged.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

def registeredStrategy : Graph.Strategy :=
  strategyOfExactSolvers
    ((Ordinary.Matching.rules c r modelExponent (affineExponent c.index)).withLinear r.operation)
    r 0 modelExponent (affineExponent c.index) fullCost (fun _ _ => h.aut) fullPrice
    (fun d hd => Ordinary.Exact.Registered.lower r hd h.aut (ordinary d hd)
      (modelAffine h d c.index) (modelAffine_priced h d c.index))
    (fun d hd => Ordinary.Exact.Registered.lower_correct r hd h.aut _ _ _ (correct d hd))
    (fun d hd => Ordinary.Exact.Registered.lower_priced r hd h.aut _ _ _ (priced d hd))
    (fun d _ => Ordinary.Layers.reindex (indexOfExactFrames c r modelExponent
      (affineExponent c.index)) (modelAffine h d c.index))
    (fun d _ => Ordinary.Layers.reindex_priced _ (modelAffine_priced h d c.index))

def registeredPlans : Graph.FirstPlans :=
  (registeredStrategy c r h ordinary correct priced).first

theorem registeredPlans_tables :
    (registeredPlans c r h ordinary correct priced).tables = frameTables r h := rfl

theorem registered_payload :
    let M := registeredPlans c r h ordinary correct priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (hf : w.FaithfulFirst),
      let y := M.run hd w hg hf
      listGroup (w.ambient y.answer) = w.answer ∧
      (w.ambient y.answer).length ≤ w.p * w.p ∧
      y.tree.cost ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d :=
  fun _ hd w hg hf =>
    (registeredStrategy c r h ordinary correct priced).first_result hd w hg hf

theorem main_of_models_and_registers {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Simulation ctx (registeredPlans c r h ordinary correct priced)) :
    UniformGI :=
  main_of_first_table controller (registeredStrategy c r h ordinary correct priced) sim

theorem main_of_models_and_linkedRegisters {ctx inner : Graph.Interface}
    (controller : Graph.Controller ctx)
    (caller : Caller ctx inner (frameTables r h))
    (sub : Intersections inner (registeredPlans c r h ordinary correct priced).services) :
    UniformGI :=
  main_of_models_and_registers c r h ordinary correct priced controller
    (link (registeredPlans c r h ordinary correct priced) caller sub)

end GI
