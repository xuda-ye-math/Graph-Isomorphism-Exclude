module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Quartic.Exact.Model
public import Isomorphism.First.Quartic.Large.Exact

@[expose] public section

/-!
# Instantiating both ordinary source blocks on the same model

The first block starts on the prefix selector's terminal frame. The
second uses the same exact solver on a whole cover, with the normal-chain
projection procedure. Their compilation inserts the partition program
and the single-frame preparation. The register reserve and block syntax
alone determine the resulting large branch.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)

abbrev Active (base : Frame.Raised.Plan) (k : ℕ) :=
  ∀ d (hd : 5 ≤ d), Exact.Model.Actions base k hd

variable {base : Frame.Raised.Plan} {k m : ℕ} (main : GI.CFSG.Factors)
    (A : Active base k) (e : ℕ)

def solvers : Large.Solvers (Frame.Quartic.Model.rules base k) :=
  fun _ hd => Frame.Quartic.Model.solver base k main hd (A _ hd)

def projections (main : GI.CFSG.Factors) (base : Frame.Raised.Plan)
    (k e : ℕ) : Large.Projections (Frame.Quartic.Model.rules base k) :=
  fun d _ => Exact.projection main d (Frame.Quartic.Model.rules base k).index e

def first : Large.FirstPlan (Exact.Model.plan base k e) :=
  Large.firstPlan (solvers main A) e (Exact.layers (Frame.Quartic.Model.rules base k).index e)

def second : Large.SecondPlan (Exact.Model.plan base k e) :=
  Large.secondPlan (solvers main A) e (Exact.layers (Frame.Quartic.Model.rules base k).index e)
    (projections main base k e)

def expansion (d : ℕ) (hd : 5 ≤ d) : Expansion (Exact.Model.plan base k e) d :=
  Exact.Model.expansion base k main hd (A d hd) (prefixSelector.choose hd) e

theorem correct (d : ℕ) (hd : 5 ≤ d) : (expansion main A e d hd).Correct :=
  Exact.Model.expansion_correct base k main hd (A d hd) (prefixSelector.choose hd) e

theorem priced (d : ℕ) (hd : 5 ≤ d) : (expansion main A e d hd).Priced :=
  Exact.Model.expansion_priced base k main hd (A d hd) (prefixSelector.choose hd) e

variable (F : Large.FirstBlock m (first main A e)) (R : Large.SecondBlock m (second main A e))

def source : Large.Algorithm m (expansion main A e) :=
  Large.exactAlgorithm (solvers main A) e (Exact.layers (Frame.Quartic.Model.rules base k).index e)
    (projections main base k e)
    (fun d hd => Frame.Quartic.Model.solver_correct base k main hd (A d hd))
    (fun d _ => Exact.projection_correct main d _ _) F R

theorem source_code : (source main A e F R).code = Large.blocks m F.code R.code := rfl

theorem stack_program (b : ℕ) :
    ((source main A e F R).stack b).program = Large.program m (Large.blocks m F.code R.code) := rfl

end GI.Quartic.Model
