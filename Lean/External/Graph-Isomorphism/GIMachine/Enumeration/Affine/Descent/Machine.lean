module

public import GIMachine.Quartic.Affine.Descent.Machine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Local instructions of the affine interpreter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine GI.RAM.First.Labels GI.RAM.First.Quartic.LabelStack

universe v

variable {i : ℕ} (D : ∀ d, Procedures d i)

def enumerationSolveLeaf : System :=
  rule (fun z : Leaf i => z.d) (fun z => z.enumerationCap) (fun z => pair z.input [])
    (fun z => .done (z.result D))

namespace Upper

variable (w : Upper i)

def enumerationBeginCall (i : ℕ) : System :=
  rule (fun w : Upper i => w.z.d) (fun w => w.z.enumerationCap) payload action

end Upper

def enumerationBeginCall := prepare (fun z : Positive i => z.d) (fun z => z.enumerationCap)
  (fun z => z.input) (Positive.staged D) (either (Upper.enumerationBeginCall i) (enumerationSolveLeaf D))

namespace Residual

variable (w : Residual i)

def enumerationBeginCall (i : ℕ) : System :=
  rule (fun w : Residual i => w.z.d) (fun w => w.z.enumerationCap) input action

end Residual

namespace Restore

variable (r : Restore i)

def enumerationFinish (i : ℕ) : System :=
  rule (fun r : Restore i => r.w.z.d) (fun r => r.w.z.enumerationCap) input (fun r => .done r.result)

end Restore

def enumerationResumed (i : ℕ) : System := arrange (fun z : Bits × Bits => pair z.1 z.2)
  (fun z => flag z.1 z.2) (either (Residual.enumerationBeginCall i) failed)

def enumerationReturned (i : ℕ) : System := arrange Return.input Return.output
  (either (Restore.enumerationFinish i) (enumerationResumed i))

def enumerationProgram := either (enumerationReturned i) (enumerationBeginCall D)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
