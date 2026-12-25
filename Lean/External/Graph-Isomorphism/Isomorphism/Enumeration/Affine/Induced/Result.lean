module

public import Isomorphism.Quartic.Affine.Induced.Result
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Digit.Interface
public import Isomorphism.Enumeration.Affine.Induced.Conditional
public import Isomorphism.Enumeration.Affine.Induced.Prepare
public import Isomorphism.Enumeration.Affine.Induced.Pull
public import Isomorphism.Enumeration.Affine.Principal.Ending
public import Isomorphism.Enumeration.Affine.Seed.Flow
public import Isomorphism.Enumeration.Affine.Short.Interface

@[expose] public section

/-!
# Execution of the principal terminal step
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (A : Frame.Images) (solve : Merged.Visible A)

include solve in
theorem save_query_enumeration :
    Descent.Routine (fun z : Principal.Final a i => z.d) (fun z => z.enumerationCap)
      Principal.Final.input (fun z => Driver.frame z.input ++ (request A z).input) := by
  intro α z k
  apply Seed.enumerationScaled (d := fun t => (z t).d) (N := fun t => (z t).N) i _ _
    (fun t => (z t).hd) (fun t => (z t).h.large)
  intro Γ hx _ hw
  have f := FinalData.read (z := z) hx
  exact (Fields.frame_word hx).append (f.enumerationKnown A solve hw).write

include solve in
theorem ending_runs_enumeration (E : Short.Engine)
    (short : Descent.EnumerationIntersections i (Price.domainPower a i) E) (digits : Digit.EnumerationRuns i E) :
    (ending A E a i).EnumerationRuns := by
  intro α z k
  have call := (enumerationPulls short (fun t => request A (z t)) (k+1)).framed (fun t => (z t).input)
  have post := enumerationComplete A E digits z k
  exact (save_query_enumeration A solve z k).seq (call.seq post)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
