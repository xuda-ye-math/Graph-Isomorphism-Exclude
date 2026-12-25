module

public import Isomorphism.LogSquared.ReplayRAM.Source
public import GIMachine.Window.LogSquared.Leaf
public import GIMachine.First.Layout
public import GIMachine.Encoding.Skip

@[expose] public section

/-! # Install the small-domain program above the live stack -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

def short (k : ℕ) (p : Program) := Program.seq (skipUnary 0) (relocate 0 (30+k) p)

variable {k t d : ℕ} {D : Direct t} {p : Program}

theorem short_run (run : LogSquaredWindow.Implements (k+64) D p)
    (j : Faithful.Input d) (small : j.degree ≤ (d+2)^t) :
    Charge (short k p) k (header d j.payload.encode) (j.encodeReply (D.answer j))
      (1 + (2*d+3) + scale d ^ D.fee) := by
  intro s hs _
  have strip := skipUnary_exec (s.set 0 (header d j.payload.encode))
    d j.payload.encode (i := 0) (State.set_here ..)
  rw [State.set_set] at strip
  have r := relocate_run 0 (30+k) p j.payload.encode (j.encodeReply (D.answer j))
    (scale d ^ D.fee) (fun a hl hh => ?_) (s.set 0 j.payload.encode)
    (State.set_here ..) (fun i hi => by rw [State.set_other _ (show i ≠ 0 by omega)]; exact hs _ hi)
    (by omega)
  · rw [State.set_set] at r
    exact strip.within.seq r
  have b := run d j small (a.set 0 j.payload.encode) (State.set_here ..) (by
    intro i hi
    rw [State.set_other _ (show i ≠ 0 by omega)]
    rcases hi with lo | hi
    · exact hl _ (by omega)
    exact hh _ (by omega))
  rw [State.set_set] at b
  exact b

end GI.LogSquared.Replay
end
