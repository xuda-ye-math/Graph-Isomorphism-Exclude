module

public import Isomorphism.LogSquared.ReplayRAM.Engine

@[expose] public section

/-! # One charged interval for the next question or the final answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Engine

open GI.Quartic.OrdinaryRAM.Regular.Layers (Script)
variable {ok : Deck → Prop} {k : ℕ} (E : Engine ok k) {x : Deck}

def turn (x : Deck) := 7 + (1 + E.rate x + (33*E.fee x+22))

theorem body (e : Entry) : e.body E.driver = .seq (e.body E.lead) (stop k) := by
  cases e <;> rfl

theorem ticks (e : Entry) : e.ticks ≤ 7 := by cases e <;> simp [Entry.ticks]

variable {e : Entry} {w q : Bits}

theorem ask (he : w.length ≤ E.fee x)
    (a : E.Starts x (true :: (Driver.frame w ++ q)) e) (s : State) (h : ready k s) (l : Bits) :
    RunsTo (e.body E.driver) (e.input (regs k) s l)
      ((regs k).start s q (true :: (Driver.frame w ++ l)))
      (1 + E.rate x + (33*E.fee x+22)) := by
  rw [E.body]
  exact ((a s h l).seq (send h _ _ _)).mono (by omega)

theorem done {u : Bits} (a : E.Starts x (false :: u) e) (s : State) (h : ready k s) (l : Bits) :
    RunsTo (e.body E.driver) (e.input (regs k) s l)
      ((regs k).returned s u l) (1 + E.rate x + (33*E.fee x+22)) := by
  rw [E.body]
  exact ((a s h l).seq (finish h _ _)).mono (by omega)

end Engine

end GI.LogSquared.Replay
end
