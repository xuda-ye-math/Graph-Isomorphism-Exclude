module

public import Isomorphism.Controller.Rooted

@[expose] public section

/-!
# Register convention for a rooted trial

The packet is sent in register zero. Only the caller uses registers
between zero and the degree register during a service invocation.
-/

namespace GI.Graph.Rooted

open RAM

def channel (deg : ℕ) (hd : 40 ≤ deg) : Interface where
  slot := 0
  degree := deg
  different := by omega
  ready s := ∀ i, deg < i → s.reg i = []

theorem prepared_iff {deg d : ℕ} {hd : 40 ≤ deg} {s : State} :
    (channel deg hd).prepared d s ↔
      (∀ i, deg < i → s.reg i = []) ∧ s.reg deg = Codec.nat.put d := Iff.rfl

end GI.Graph.Rooted
