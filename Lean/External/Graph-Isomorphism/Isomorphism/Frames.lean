module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Structural
public import GIReduce.Table.Fixed.Prefix.MatchingFrames
public import GIReduce.Vector.Affine.Cuts.Charge
public import GIReduce.Vector.Affine.Induced.Power

@[expose] public section

/-!
# A graph strategy from one residual intersection algorithm

The supplied solver is invoked on ordinary product frames only after
the solvable, bounded affine, narrow perfect and projected matching
tests have failed. The bounded affine algorithm includes the principal
irreducible linear case. All short requests share the same engine.

The one group classification input specifies the concrete simple models.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables

def shortEngine : Vector.Affine.Short.Engine := ⟨Window.Bridge.algorithm, Window.Bridge.correct⟩

def affineExponent (k : ℕ) :=
  7 + max 40 (Vector.Affine.leafPower modelExponent k fullCost
    (Vector.Affine.principalExponent modelExponent k fullCost))

def modelAffine (h : GI.CFSG.Factors) (d k : ℕ) :
    Inflated.AffineSolver d k :=
  (Vector.Affine.procedures shortEngine h.aut (Vector.Affine.selector d k)
    (Vector.Affine.principal shortEngine h.aut k)).solver

theorem modelAffine_priced (h : GI.CFSG.Factors) (d k : ℕ) :
    (modelAffine h d k).Priced (affineExponent k) :=
  Vector.Affine.affine_priced shortEngine h.aut _ fullPrice
    (Vector.Affine.principal_priced shortEngine h.aut k fullPrice)

variable (c : Ordinary.Rules) (r : Rates) (k : ℕ)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d),
      Ordinary.Matching.Residual c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

def frameStrategy : Graph.Strategy :=
  strategyOfMatchingFrames c r k modelExponent (affineExponent c.index) fullCost
    (fun _ _ => h.aut) fullPrice ordinary correct priced
    (fun d _ => modelAffine h d c.index)
    (fun d _ => modelAffine_priced h d c.index)

theorem frame_payload :
    let M := frameStrategy c r k h ordinary correct priced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hg : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd hg) = w.answer ∧
      (M.reply w hd hg).length ≤ w.p * w.p ∧
      (M.raw w hd hg).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w hg hf
  exact ⟨(M.correct hd w hg hf).1,(M.correct hd w hg hf).2,M.price hd w hg⟩

theorem main_of_models_and_frames {ctx : Graph.Interface}
    (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx
      (frameStrategy c r k h ordinary correct priced)) :
    UniformGI :=
  main_of_services controller _ sim

end GI
