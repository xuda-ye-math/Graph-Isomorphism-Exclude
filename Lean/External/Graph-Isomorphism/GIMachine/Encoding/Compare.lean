module

public import GIMachine.Encoding.Unary
public import GIMachine.Bounded

@[expose] public section

/-!
# Destructive natural-number comparison

The first register is a counter. The second has a zero terminator. After
simultaneous pops the terminator is at the top exactly in the equality
case. The branch cleans both registers before executing its continuation.
-/

namespace GI.RAM

def cancel (i j : Nat) : Program :=
  .loop (.nonempty i) (.seq (.op (.pop i)) (.op (.pop j)))

def onMarker (j : Nat) (yes no : Program) : Program :=
  .branch (.empty j) no (.branch (.top j) no yes)

def onEqual (i j : Nat) (yes no : Program) : Program :=
  .seq (cancel i j) (onMarker j (.seq (clear j) yes) (.seq (clear j) no))

variable {i j : Nat} {s t : State} {yes no : Program} {x y b : Nat}

theorem cancel_exec (s : State) (hij : i ≠ j) (n : Nat) (hi : s.reg i = ones n) :
    Executes (cancel i j) s ((s.set i []).set j ((s.reg j).drop n)) (4*n+1) := by
  induction n generalizing s with
  | zero =>
    rw [List.drop_zero, s.set_eq (show s.reg i = [] from hi), State.set_id]
    exact .loop_stop (by simp [Test.eval, hi])
  | succ n ih =>
    rw [ones_succ] at hi
    have step := (Executes.op s (.pop i)).seq (Executes.op _ (.pop j))
    have h := Executes.loop_step (b := .nonempty i) (by simp [Test.eval, hi]) step
      (ih _ (by simp [Op.apply, hij, hi]))
    simp [Op.apply, Op.cost, hij.symm, State.swap_set _ hij.symm, List.drop_tail] at h
    rw [show 4 * (n+1) + 1 = 1 + (1 + 1 + 1) + (4*n+1) by omega]
    exact h

theorem marker_exec (h : s.reg j = (Codec.nat.put y).drop x)
    (exec : RunsTo (if x = y then yes else no) s t b) :
    RunsTo (onMarker j yes no) s t (2+b) := by
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · rw [ite_eq_right (Nat.ne_of_lt lt)] at exec
    have top : s.reg j = true :: ((ones (y - x - 1)) ++ [false]) := by
      rw [h]
      change (ones y ++ [false]).drop x = _
      rw [List.drop_append_of_le_length (by simp; omega)]
      unfold ones
      rw [List.drop_replicate, show y - x = (y - x - 1) + 1 by omega, List.replicate_succ]
      rfl
    unfold onMarker
    rw [show 2+b = 1+(1+b) by omega]
    exact .choose_no (by simp [Test.eval, top]) (.choose_yes (by simp [Test.eval, top]) exec)
  · subst x
    rw [ite_eq_left rfl] at exec
    have last : s.reg j = [false] := by
      rw [h]
      change (ones y ++ [false]).drop y = _
      simpa only [ones_length] using List.drop_left (l₁ := ones y) (l₂ := [false])
    unfold onMarker
    rw [show 2+b = 1+(1+b) by omega]
    exact .choose_no (by simp [Test.eval, last]) (.choose_no (by simp [Test.eval, last]) exec)
  · rw [ite_eq_right (Nat.ne_of_gt gt)] at exec
    have he : s.reg j = [] := h.trans (List.drop_eq_nil_of_le (by rw [Codec.nat_length]; omega))
    exact (RunsTo.choose_yes (b := .empty j) (q := .branch (.top j) no yes)
      (by simp [Test.eval, he]) exec).mono (by omega)

theorem onEqual_exec (hij : i ≠ j) (hi : s.reg i = ones x) (hj : s.reg j = Codec.nat.put y)
    (exec : RunsTo (if x = y then yes else no) ((s.set i []).set j []) t b) :
    RunsTo (onEqual i j yes no) s t (4*x + 2*y + 8 + b) := by
  have base := cancel_exec s hij x hi
  let u := (s.set i []).set j ((s.reg j).drop x)
  have clearBlock : RunsTo (clear j) u ((s.set i []).set j []) (2*y+3) := by
    have h := (clear_exec u j _ (State.set_here ..)).within
    rw [show u.set j [] = (s.set i []).set j [] by simp [u]] at h
    apply h.mono
    rw [hj, List.length_drop, Codec.nat_length]
    omega
  have branch := clearBlock.seq exec
  rw [apply_ite (Program.seq (clear j))] at branch
  have h := base.within.seq (marker_exec (s := u) (j := j) (x := x) (y := y)
    (by simp [u, hj]) branch)
  exact h.mono (by omega)

end GI.RAM
