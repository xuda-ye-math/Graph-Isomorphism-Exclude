module

public import Isomorphism.Quartic.Model.Entry
public import Isomorphism.First.Quartic.First.Replay.Local

@[expose] public section

/-!
# Replaying the transcript from either physical entry

The same finite program must serve both entries. For each valid prefix
it returns the next visible question or the final answer. Local charges
do not add bits to the transcript.
-/

namespace GI.Quartic.Large.Entry

open GI.RAM GI.Faithful
open GI.Quartic.Large.Replay (Reached event)

structure Replay (k : ℕ) {c : Ordinary.Rules} (S : Solvers c) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Ordinary.Frame j) (he : F.Exact),
    Entry F → j.Compact → ∀ (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z : F.Request c, z.val.Good (f z)) →
    let root := (S d hd).expand j F he
    ∀ v q, Reached f root v q → ∀ s : State, FrameTable.Promotion.Ports (6+k) s →
    s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 v) (s.set 0 (event q)) (A*(2+d+root.localCost f+v.length)^b)

def restrict {k : ℕ} {c : Ordinary.Rules} {S : Solvers c} (R : Large.Replay k S) :
    Replay k S where
  code := R.code
  A := R.A
  b := R.b
  run d hd j F he _ := R.run d hd j F he

end GI.Quartic.Large.Entry
