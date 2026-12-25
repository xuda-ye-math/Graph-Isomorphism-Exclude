module

public import GIMachine.Quartic.Affine.Descent.Machine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Local instructions of the affine interpreter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

universe v

variable {i : ℕ} (D : ∀ d, Procedures d i)

def singleExponentialSolveLeaf : System :=
  rule (fun z : Leaf i => z.d) (fun z => z.singleExponentialCap) (fun z => pair z.input [])
    (fun z => .done (z.result D))

namespace Upper

variable (w : Upper i)

def singleExponentialBeginCall (i : ℕ) : System :=
  rule (fun w : Upper i => w.z.d) (fun w => w.z.singleExponentialCap) payload action

end Upper

def singleExponentialBeginCall := prepare (fun z : Positive i => z.d) (fun z => z.singleExponentialCap)
  (fun z => z.input) (Positive.staged D) (either (Upper.singleExponentialBeginCall i) (singleExponentialSolveLeaf D))

namespace Residual

variable (w : Residual i)

def singleExponentialBeginCall (i : ℕ) : System :=
  rule (fun w : Residual i => w.z.d) (fun w => w.z.singleExponentialCap) input action

end Residual

namespace Restore

variable (r : Restore i)

def singleExponentialFinish (i : ℕ) : System :=
  rule (fun r : Restore i => r.w.z.d) (fun r => r.w.z.singleExponentialCap) input (fun r => .done r.result)

end Restore

def singleExponentialResumed (i : ℕ) : System := arrange (fun z : Bits × Bits => pair z.1 z.2)
  (fun z => flag z.1 z.2) (either (Residual.singleExponentialBeginCall i) failed)

def singleExponentialReturned (i : ℕ) : System := arrange Return.input Return.output
  (either (Restore.singleExponentialFinish i) (singleExponentialResumed i))

def singleExponentialProgram := either (singleExponentialReturned i) (singleExponentialBeginCall D)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
