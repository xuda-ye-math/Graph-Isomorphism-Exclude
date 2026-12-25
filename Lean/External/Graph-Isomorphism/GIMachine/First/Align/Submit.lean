module

public import GIMachine.First.Align.Counter
public import GIMachine.First.Cell.Run
public import GIMachine.First.Request.Restore
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# A complete transporter on one input register

The optional reply is the exact projected coset. No generator
compression takes place, so two executions using different first
columns can subsequently be paired by position.
-/

noncomputable section

namespace GI.RAM.First.Align

open Window GI.Faithful

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)

def release := Program.seq (.seq (clear 8) (clear 2)) Request.discard

theorem release_run (s : State) (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = [])
    (he : ∀ r, 25 ≤ r → r ≤ 28 → s.reg r = []) :
    RunsTo release (setup ps i j s) s
      (4*x + 2*x + 2*p + 200*(p+x+1)^2*(ps.length+1) + 11) := by
  let t := Request.fixed ps s
  have h := (clear_exec (counted i j t) 8 (ones (i.val+1)) (State.set_here ..)).seq
    (clear_exec _ 2 (ones (j.val+1)) (by simp [counted]))
  have h₂' : t.reg 2 = [] := h₂
  have h₈' : t.reg 8 = [] := h₈
  simp (disch := decide) only [counted,State.set_set,State.set_eq _ h₂',ones_length,
    State.set_eq _ (show (t.set 2 (ones (j.val+1))).reg 8 = [] from h₈')] at h
  have e := Request.discard_run (ones x) (ones p) (Request.args ps) [] s he
  erw [State.set_eq _ (show (Request.fixed ps s).reg 28 = [] from he 28 (by decide) (by decide)),
    ones_length,ones_length,List.length_nil] at e
  refine (h.within.seq e).mono ?_
  have hlen := Request.args_length ps
  rw [Nat.mul_assoc 100] at hlen
  rw [Nat.mul_assoc 200]
  omega

def reply := (Payload.cosetCodec p).option.put (transport ps i j)

variable (C : CellSolver) (k : ℕ)

def submit := Program.seq prepare (.seq (Entry.submit C k) release)

def submitCost (p x m : ℕ) :=
  1 + (1 + 1800*(p+x+1)^4*(m+1) + (8*x+7)) +
    (1 + Entry.price C k p x m + (4*x+2*x+2*p+200*(p+x+1)^2*(m+1)+11))

theorem submit_run (s : State) (hl : low s) (hh : high k s) :
    RunsTo (submit C k) (s.set 0 (request ps i j)) (s.set 1 (reply ps i j))
      (submitCost C k p x ps.length) := by
  let t := setup ps i j s
  have space (r : ℕ) (hr : r ≠ 8) (h₂ : r ≠ 2) (h₁ : r ≠ 25) (hc : r ≠ 26) (hd : r ≠ 27) :
      t.reg r = s.reg r := by simp [t,setup,counted,Request.fixed,hr,h₂,h₁,hc,hd]
  have he : Entry.empty t := by
    intro r hr hu h₈
    rw [space r h₈ (by omega) (by omega) (by omega) (by omega)]
    exact hl r (by omega)
  have hf : high k t := by
    intro r hr
    rw [space r (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hh r hr
  have h := Entry.submit_run C k ps i j t (State.set_here ..) (by simp [t,setup,counted])
    (by simp [t,setup,counted,Request.fixed]) he hf
  rw [show t.reg 1 = [] from hl 1 (by decide),List.append_nil] at h
  have a := release_run ps i j (s.set 1 (reply ps i j)) (hl 2 (by decide)) (hl 8 (by decide))
    (by intro r h₁ h₂; rw [State.set_other _ (show r ≠ 1 by omega)]; exact hl r (by omega))
  have e : t.set 1 (reply ps i j) = setup ps i j (s.set 1 (reply ps i j)) := by
    unfold t setup counted Request.fixed
    rw [State.swap_set _ (show 8 ≠ 1 by decide),State.swap_set _ (show 2 ≠ 1 by decide),
      State.swap_set _ (show 27 ≠ 1 by decide),State.swap_set _ (show 26 ≠ 1 by decide),
      State.swap_set _ (show 25 ≠ 1 by decide)]
  rw [← e] at a
  exact (prepare_run ps i j s hl).seq (h.seq a)

def program := Program.seq (submit C k) Request.move

theorem run (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program C k) (s.set 0 (request ps i j)) (s.set 0 (reply ps i j))
      (11*submitCost C k p x ps.length+4) := by
  have h := submit_run ps i j C k s hl hh
  have size := Driver.register_length h 1
  rw [State.set_here,State.set_other _ (show 1 ≠ 0 by decide),hl 1 (by decide),
    List.length_nil] at size
  exact (h.seq (Request.move_run s _ (hl 0 (by decide)) (hl 1 (by decide))
    (hl 29 (by decide)))).mono (by omega)

end GI.RAM.First.Align
