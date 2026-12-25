module

public import Isomorphism.First.Quartic.Ordinary.Residual.Visible
public import Isomorphism.First.Quartic.Ordinary.Residual.Model

@[expose] public section

/-!
# Installing the top data on the root entry

The initial tape remains in slot 32+m. All higher registers and the
low working registers are available to the insertion program. Every
later call already carries its top data on the wire.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary

structure Prepare (m : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (d : ℕ), 5 ≤ d → ∀ (j : Internal d) (F : Frame j),
    F.Exact → Large.Entry F → j.Compact → ∀ s : State, Ports (7+m) s →
      RunsTo code (s.set 0 (initial F)) (s.set 0 (initialVisible F))
        (A * ((packet F).length+1)^b)

end GI.Quartic.OrdinaryRAM
