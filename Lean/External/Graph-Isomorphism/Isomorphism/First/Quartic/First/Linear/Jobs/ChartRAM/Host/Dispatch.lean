module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Posted

@[expose] public section

/-!
# From an expanded chart body to a visible action
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

namespace Host

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

theorem display (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    (z : (extraJobs R t e hd k).Job) (A : Step P z)
    (hp : Posted T hd (auxWire R t e hd k) P f (.inr z)
      (packetAt z).word (packetAt z).output A.body (A.visits f)) :
    GI.Quartic.Large.Linear.Jobs.Visible.Displays P f z A (Supports T) :=
  hp

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
