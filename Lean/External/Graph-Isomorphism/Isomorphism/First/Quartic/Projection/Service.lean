module

public import Isomorphism.First.Quartic.Large.Exact
public import Isomorphism.First.Alternative.Short.Second.Visible

@[expose] public section

/-!
# Register contract for a top projection

The input is the visible size bound followed by the top packet. The
program replaces it with a coset in the given wreath numbering. It
preserves the parameter, the suspended ordinary job and its saved request.
-/

namespace GI.Quartic.Large

open GI.Faithful.Ordinary (Rules)
open GI.RAM.ShortRead.Second (project answer)

structure TopProgram (k : ℕ) {c : Rules} (P : Projections c) where
  code : RAM.Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : Faithful.TopQuestion d)
    (h : Faithful.SmallIndex c.index N t) (s : RAM.State),
    s.reg 26 = Codec.nat.put d →
    (∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 33 + k ≤ i → s.reg i = []) →
    let z := (P d hd).solve N t h
    RAM.RunsTo code (s.set 0 (project N t)) (s.set 0 (answer t z.1)) (A * (N+2+d+z.2)^b)

end GI.Quartic.Large
