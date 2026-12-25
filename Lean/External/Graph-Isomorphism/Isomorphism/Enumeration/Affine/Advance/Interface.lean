module

public import Isomorphism.Quartic.Affine.Advance.Interface
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Enumeration bound for advance interface
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

set_option maxHeartbeats 35000 in
structure EnumerationAdvances (i : ℕ) {a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a) : Prop where
  abelian : Descent.Routine (fun z : AbelianCase i => z.d) (fun z => z.enumerationCap)
    AbelianCase.argument (fun z => advanceCode z.u (z.step a))
  perfect : Descent.Routine (fun z : PerfectCase i => z.d) (fun z => z.enumerationCap)
    PerfectCase.argument (fun z => advanceCode z.u (z.step H))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
