module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Services
public import GITheory.Group.Classification.Explicit
public import GIReduce.Table.Fixed.Prefix.Inflation

@[expose] public section

/-!
# Composition with the classified groups and the affine service

The classification input is a statement about finite simple groups.
The four algorithms, their charges, and the two bit programs remain
explicit. No top-projection solver is part of this interface.
-/

namespace GI

open GI.Faithful GI.Tables

noncomputable def modelExponent : ℕ := max 17408 ((2 * GI.CFSG.rootExponent)^2)

variable (p : Parameters) (r : Rates) (k b : ℕ)
  (h : GI.CFSG.Factors)
  (A : ∀ d, 5 ≤ d → Inflated.Services p d modelExponent b)
  (valid : ∀ d hd, (A d hd).Correct)
  (priced : ∀ d hd, (A d hd).Priced)

noncomputable def modelStrategy : Graph.Strategy :=
  strategyOfInflation p r k modelExponent b (fun _ _ => h.aut) A valid priced

theorem model_payload :
    let M := modelStrategy p r k b h A valid priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd hg) = w.answer ∧
      (M.reply w hd hg).length ≤ w.p * w.p ∧
      (M.raw w hd hg).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d :=
  payload_of_inflation p r k modelExponent b (fun _ _ => h.aut) A valid priced

theorem main_of_models_and_services {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (modelStrategy p r k b h A valid priced)) :
    UniformGI :=
  main_of_services controller _ sim

end GI
