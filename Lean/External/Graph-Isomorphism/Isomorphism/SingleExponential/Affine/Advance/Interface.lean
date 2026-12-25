module

public import Isomorphism.Quartic.Affine.Advance.Interface
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# SingleExponential bound for advance interface
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

set_option maxHeartbeats 35000 in
structure SingleExponentialAdvances (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : Prop where
  abelian : Descent.Routine (fun z : AbelianCase i => z.d) (fun z => z.singleExponentialCap)
    AbelianCase.argument (fun z => advanceCode z.u (z.step a))
  perfect : Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.singleExponentialCap)
    PerfectCase.argument (fun z => advanceCode z.u (z.step H))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
