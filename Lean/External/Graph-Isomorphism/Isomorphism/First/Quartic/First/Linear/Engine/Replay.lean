module

public import Isomorphism.First.Quartic.First.Linear.Engine.Program
public import Isomorphism.First.Quartic.Ordinary.Primitive.Program
public import Isomorphism.First.Quartic.Ordinary.Ports.Program
public import Isomorphism.First.Quartic.First.Linear.Entry

@[expose] public section

/-!
# Ordinary replay with the executable linear branches

The direct attempt, quotient test and positive reply all use the
same normal-chain controller. The remaining branch starts only when
the attempt fails and the proposed quotient does not fit.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine

open GI.Faithful
open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

variable {k : ℕ} {c : Ordinary.Rules} {S : Family c}

def replay (solve : Solver) (e : ℕ) (r : Residual k S Entry) :
    Entry.Replay k (fun d hd => (S d hd).lower e) :=
  let p := primitives (traversal solve)
  entryReplay (staticProbe (p.first k e) ((p.test k e).test c)) (p.finish k c e) r

end GI.Quartic.Large.Linear.Engine
