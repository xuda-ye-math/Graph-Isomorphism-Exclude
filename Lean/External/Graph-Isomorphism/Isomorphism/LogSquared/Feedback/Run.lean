module

public import Isomorphism.LogSquared.Feedback.Loop

@[expose] public section

/-!
# A closed replay program given a child program

The child is a fixed piece of RAM syntax. Its charge is paid once per
actual request. Empty logs still pay for the initial turn and final pop.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

namespace Machine

variable {ok : Deck → Prop} {k : ℕ} (M : Machine ok k)

def run (child init : Program) : Program :=
  .seq init (.seq M.turn (.seq (M.loop child) (.op (.pop 0))))

def fee (x : Deck) (n t : ℕ) :=
  1+t+(1+M.A*x.space^M.b+(1+(x.log.length * M.price x n + 1)+1))

theorem run_charge {child init : Program} {x : Deck} {n t : ℕ}
    (hx : ok x) (hc : x.children child k n)
    (hi : Charge init k (header x.d x.body) (x.saved []) t) :
    Charge (M.run child init) k (header x.d x.body) x.answer (M.fee x n t) := by
  intro s hs clean
  have exit := Executes.op (s.set 0 (false :: x.answer)) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at exit
  have start := hi s hs clean
  have first := M.step x hx [] x.log rfl s hs clean
  have loop := M.replay child x n hx hc [] x.log rfl s hs clean
  exact start.seq (first.seq (loop.seq exit.within))

end Machine

end GI.LogSquared.Feedback
end
