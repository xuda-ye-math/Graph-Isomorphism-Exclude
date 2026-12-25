module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Models
public import GIReduce.Table.Fixed.Prefix.Structural

@[expose] public section

/-!
# Graph isomorphism with three structural services

The fixed string program discharges direct intersection for all
parameters. Only its price exponent is extracted from an existence
statement. It does not select the algorithm or any output.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables

def fullCost := Classical.choose Window.Bridge.priced

theorem fullPrice : Window.Bridge.algorithm.Priced fullCost :=
  Classical.choose_spec Window.Bridge.priced

variable (p : Parameters) (r : Rates) (k b : ℕ)
  (h : GI.CFSG.Factors)
  (A : ∀ d, 5 ≤ d → Window.Services p d modelExponent b)
  (valid : ∀ d hd, (A d hd).Correct)
  (priced : ∀ d hd, (A d hd).Priced)

def structuralStrategy : Graph.Strategy :=
  strategyOfStructural p r k modelExponent b fullCost (fun _ _ => h.aut) fullPrice A valid priced

theorem structural_payload :
    let M := structuralStrategy p r k b h A valid priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd hg) = w.answer ∧
      (M.reply w hd hg).length ≤ w.p * w.p ∧
      (M.raw w hd hg).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w hg hf
  exact ⟨(M.correct hd w hg hf).1,(M.correct hd w hg hf).2,M.price hd w hg⟩

theorem main_of_models_and_structural {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (structuralStrategy p r k b h A valid priced)) :
    UniformGI :=
  main_of_services controller _ sim

end GI
