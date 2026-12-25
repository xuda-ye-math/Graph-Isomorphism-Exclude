module

public import GIMachine.First.Quartic.Segments.Moves

@[expose] public section

/-!
# Suspending a queue before a child

Save only the current continuation on the return stack. The first
payload becomes the input to the conjunction block, and the second
waits in one private register. The older stack is never copied.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine

def stored (deg : ℕ) (s : State) (x : Bits) :=
  Control.bank deg s (Driver.frame (Control.middle x) ++ s.reg (Control.stack deg))

def held (deg : ℕ) (s : State) (x v : Bits) := (stored deg s x).set (slot deg) v

def loadCost (u v x : Bits) := 26*u.length + 16*v.length + 17*(Control.middle x).length + 37

variable (deg : ℕ) (s : State)

theorem save_run (h₂ : s.reg 2 = []) (x : Bits) :
    RunsTo (save deg) (s.set 0 x) ((stored deg s x).set 0 []) (17*(Control.middle x).length+17) := by
  have a := Driver.save_exec (s.set 0 (Control.middle x))
    (show 0 ≠ Control.stack deg by unfold Control.stack; omega)
    (show 0 ≠ 2 by decide) (by unfold Control.stack; omega)
    (Control.middle x) (State.set_here ..)
    (by rw [State.set_other _ (by decide)]; exact h₂)
  have b := a.seq (Executes.op _ (.pop (Control.stack deg)))
  rw [State.set_set,State.set_other _ (show Control.stack deg ≠ 0 by unfold Control.stack; omega),
    Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set,State.swap_set _
    (show 0 ≠ Control.stack deg by unfold Control.stack; omega)] at b
  exact ((mark_run s x).seq b.within).mono (by omega)

variable (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (he : s.reg (slot deg) = [])

include h₁ h₂ he in
theorem load_run (u v x : Bits) :
    RunsTo (load deg) (s.set 0 (Driver.frame u ++ (Driver.frame v ++ x)))
      ((held deg s x v).set 0 u) (loadCost u v x) := by
  let t := (s.set 1 u).set (slot deg) v
  let y := Driver.frame v ++ x
  let r := (held deg s x v).set 0 []
  have a := Driver.restore_exec (s.set 0 (Driver.frame u ++ y))
    (show 1 ≠ 0 by decide) (show 1 ≠ 2 by decide) (by decide) u y
    (by rw [State.set_other _ (by decide)]; exact h₁)
    (by rw [State.set_other _ (by decide)]; exact h₂) (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 1 by decide),State.set_set] at a
  have b := Driver.restore_exec ((s.set 1 u).set 0 y)
    (show slot deg ≠ 0 by unfold slot; omega)
    (show slot deg ≠ 2 by unfold slot; omega) (by decide) v x
    (by simp (disch := first | decide | unfold slot; omega) only [State.set_other,he])
    (by simp only [State.set_other _ (show 2 ≠ 0 by decide),State.set_other _
      (show 2 ≠ 1 by decide),h₂]) (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ slot deg by unfold slot; omega),State.set_set] at b
  have c := save_run deg t
    (by simp (disch := first | decide | unfold slot; omega) only [t,State.set_other,h₂]) x
  have eq : (stored deg t x).set 0 [] = r.set 1 u := by
    unfold r held stored Control.bank t
    rw [State.set_other _ (show Control.stack deg ≠ slot deg by unfold Control.stack slot; omega),
      State.set_other _ (show Control.stack deg ≠ 1 by unfold Control.stack; omega),
      State.swap_set _ (show slot deg ≠ Control.stack deg by unfold slot Control.stack; omega),
      State.swap_set _ (show 1 ≠ Control.stack deg by unfold Control.stack; omega),
      State.swap_set _ (show 1 ≠ slot deg by unfold slot; omega),
      State.swap_set _ (show 1 ≠ 0 by decide)]
  rw [eq] at c
  have d := move_run 1 (by decide) r u
    (by simp (disch := omega) only
      [r,held,stored,Control.bank,slot,Control.stack,State.set_other,h₁])
    (by simp (disch := omega) only
      [r,held,stored,Control.bank,slot,Control.stack,State.set_other,h₂])
  rw [show r = _ from rfl,State.set_here,List.append_nil,State.set_set] at d
  have step := a.within.seq (b.within.seq (c.seq d))
  exact step.mono (by unfold loadCost; omega)

include h₂ he in
theorem release_run (x v z : Bits) :
    RunsTo (move (slot deg)) ((held deg s x v).set 0 z)
      ((stored deg s x).set 0 (v ++ z)) (10*v.length+3) := by
  have h := move_run (slot deg) (by unfold slot; omega) ((stored deg s x).set 0 z) v
    (by rw [State.set_other _ (show slot deg ≠ 0 by unfold slot; omega),stored,Control.bank,
          State.set_other _ (show slot deg ≠ Control.stack deg by unfold slot Control.stack; omega)]
        exact he)
    (by simp (disch := first | decide | unfold Control.stack; omega) only
      [stored,Control.bank,State.set_other,h₂])
  rw [State.swap_set _ (show 0 ≠ slot deg by unfold slot; omega),
    State.set_here,State.set_set] at h
  exact h

end GI.Quartic.Table.Lower.Segments
