module

public import Isomorphism.Quartic.Affine.Nonprincipal.Backend
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A replaceable perfect-section subroutine
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open GI.Vector.Affine GI.FiniteAlgebra.Transport Descent

namespace Backend

variable {i : ℕ} (b : Backend i)

def singleExponentialRoutine := Routine (fun z : PerfectCase i => z.d) (fun z => z.singleExponentialCap)
  PerfectCase.input (fun z => Solvable.reply z.u (b.answer z))

variable {a : ℕ} (E : Short.Engine) (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

end Backend
end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
