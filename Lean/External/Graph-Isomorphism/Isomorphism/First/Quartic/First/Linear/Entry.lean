module

public import Isomorphism.First.Quartic.First.Linear.Compile
public import Isomorphism.Quartic.Model.Entry.Replay

@[expose] public section

/-!
# Replay on the two physical entries

Both the selected partition and the whole frame use the same finite
program. The proof imposes no obligations on unrelated exact frames.
-/

namespace GI.Quartic.Large.Linear

open GI.Faithful

variable {k e : ℕ} {c : Ordinary.Rules} {S : Family c}

def entryReplay (p : Probe k c e Entry) (a : Positive k c e Entry)
    (r : Residual k S Entry) : Entry.Replay k (fun d hd => (S d hd).lower e) where
  code := code p a r
  A := coefficient p a r
  b := exponent p a r
  run := replay_run p a r

end GI.Quartic.Large.Linear
