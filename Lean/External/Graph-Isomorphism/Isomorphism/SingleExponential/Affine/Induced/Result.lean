module

public import Isomorphism.Quartic.Affine.Induced.Result
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Digit.Interface
public import Isomorphism.SingleExponential.Affine.Induced.Conditional
public import Isomorphism.SingleExponential.Affine.Induced.Prepare
public import Isomorphism.SingleExponential.Affine.Induced.Pull
public import Isomorphism.SingleExponential.Affine.Principal.Ending
public import Isomorphism.SingleExponential.Affine.Seed.Flow
public import Isomorphism.SingleExponential.Affine.Short.Interface

@[expose] public section

/-!
# Execution of the principal terminal step
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (A : Frame.Images) (solve : Merged.VisibleAt A (fun n => 2^n))

include solve in
theorem save_query_singleExponential :
    Descent.Routine (fun z : Principal.Final a i => z.d) (fun z => z.singleExponentialCap)
      Principal.Final.input (fun z => Driver.frame z.input ++ (request A z).input) := by
  intro α z k
  apply Seed.singleExponentialScaled (d := fun t => (z t).d) (N := fun t => (z t).N) i _ _
    (fun t => (z t).hd) (fun t => (z t).h.large)
  intro Γ hx _ hw
  have f := FinalData.read (z := z) hx
  exact (Fields.frame_word hx).append (f.singleExponentialKnown A solve hw).write

include solve in
theorem ending_runs_singleExponential (E : Short.Engine)
    (short : Descent.SingleExponentialIntersections i (Price.domainPower a i) E) (digits : Digit.SingleExponentialRuns i E) :
    (ending A E a i).SingleExponentialRuns := by
  intro α z k
  have call := (singleExponentialPulls short (fun t => request A (z t)) (k+1)).framed (fun t => (z t).input)
  have post := singleExponentialComplete A E digits z k
  exact (save_query_singleExponential A solve z k).seq (call.seq post)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
