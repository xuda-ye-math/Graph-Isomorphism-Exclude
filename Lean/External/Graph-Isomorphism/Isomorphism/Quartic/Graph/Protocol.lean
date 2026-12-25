module

public import GIModel.Quartic
public import Isomorphism.Protocol

@[expose] public section

/-!
# A quartic string stabilizer on the graph controller's registers

The program has one code for all internal degrees. It receives the
measured degree and the paired actions. The mathematical reply generates
the whole stabilizer and fits the caller's compressed list bound.
-/

namespace GI.Quartic

open GI.Graph GI.RAM

structure StringImplementation (ctx : Interface) where
  program : Program
  C : ℕ
  a : ℕ
  b : ℕ
  solve : ∀ d, StringSolver d
  short : ∀ d, 5 ≤ d → Compressed (solve d)
  execute : ∀ d, 5 ≤ d → Block.Implements program (ctx.port (solve d))
    (fun q => QuarticBudget C a b q.payload.encode.length d)

namespace StringImplementation

variable {ctx : Interface} (I : StringImplementation ctx) {d : ℕ}

/-- One real invocation restores the complete state outside the reply register. -/
theorem invocation (hd : 5 ≤ d) (q : Request d) (s : State)
    (ready : ctx.prepared d s) (input : s.reg ctx.slot = q.payload.encode) :
    ∃ cost, Executes I.program s (s.set ctx.slot (replyBits q (I.solve d q))) cost ∧
      cost ≤ QuarticBudget I.C I.a I.b q.payload.encode.length d :=
  I.execute d hd q s _ ⟨ready, input, rfl⟩

end StringImplementation

end GI.Quartic
