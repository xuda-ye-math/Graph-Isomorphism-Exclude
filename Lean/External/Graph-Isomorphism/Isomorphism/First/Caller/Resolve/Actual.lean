module

public import Isomorphism.First.Caller.Resolve.Kernel
public import GIMachine.First.Compress.Program

@[expose] public section

/-!
# The raw table kernel with verified bit-level request compression

The compiled code has one copy of the same compression procedure at
each syntactic call site. The time exponent is independent of the
number of call sites and the run-time depth of the table recursion.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Resolve.RawKernel

open GI.RAM GI.Tables

variable {deg k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d} (K : RawKernel deg k T)

def actual : Kernel deg k T := K.kernel First.Compress.routine

theorem actual_linked (P : Program) :
    K.actual.code.link P = K.code.link (.seq (prepare First.Compress.routine k) P) :=
  K.linked First.Compress.routine P

theorem actual_price :
    K.actual.A = K.A + (1 + coefficient First.Compress.routine k) ∧
      K.actual.b = max K.b (8 * 120) := by
  rw [actual, (K.price_eq First.Compress.routine).1, (K.price_eq First.Compress.routine).2]
  exact ⟨rfl, rfl⟩

end GI.Graph.FirstPlans.Frame.Resolve.RawKernel
