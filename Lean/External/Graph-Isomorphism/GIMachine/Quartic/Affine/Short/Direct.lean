module

public import GIMachine.Window.Direct
public import GIReduce.Vector.Affine.Assembly.Concrete

@[expose] public section

/-!
# Running the verified full-domain string machine

The call port is register zero. Seven additional saved registers
move the direct solver's temporary area above register 32 and any
reserved continuation registers.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open GI.Faithful GI.Vector.Affine

theorem direct (k : ℕ) {n : ℕ} (s t : GeneratorCoset (Perm n)) (r : State)
    (hs : ∀ j, (1 ≤ j ∧ j ≤ 25) ∨ 33+k ≤ j → r.reg j = []) :
    RunsTo (GI.RAM.Window.directProgram (k+7)) (r.set 0 (Short.query s t).payload.encode)
      (r.set 0 ((Short.query s t).encodeReply
        (GI.Faithful.Window.apply Short.concrete.algorithm 1 (Short.query s t)).1))
      (GI.RAM.Window.directFactor (k+7) * ((Short.run s t Short.concrete).2)^120) := by
  have h := GI.RAM.Window.direct_run (k+7) 1 (Short.query s t)
    (r.set 0 (Short.query s t).payload.encode) (State.set_here ..)
    (fun j hj => (r.set_other (by omega : j ≠ 0) _).trans (hs j (by omega)))
  rw [State.set_set] at h
  exact h

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
