module

public import GIMachine.Graph.Degree

@[expose] public section

/-!
# Inspecting the graph pair without consuming it

Register 6 holds a private copy during the row scans. At exit only
register 1 has changed. In particular every bit of the original order
and the two adjacency lists is still available for the traversal.
-/

namespace GI.RAM.GraphControl

variable {n : ℕ}

def restore : Program := .seq (transfer 6 7) (transfer 7 0)

theorem restore_exec (s : State) (w : Bits)
    (h₀ : s.reg 0 = []) (h₆ : s.reg 6 = w) (h₇ : s.reg 7 = []) :
    Executes restore s ((s.set 6 []).set 0 w) (10*w.length + 3) := by
  have first := transfer_exec s (show 6 ≠ 7 by decide) w h₆
  rw [h₇,List.append_nil] at first
  have h := first.seq (transfer_exec _ (show 7 ≠ 0 by decide) _ (State.set_here ..))
  simp [List.length_reverse, h₀, State.swap_set _ (show 6 ≠ 7 by decide), s.set_eq h₇] at h
  rw [show 10*w.length + 3 = 1 + (5*w.length + 1) + (5*w.length + 1) by omega]
  exact h

def inspect : Program :=
  .seq (copy 0 6 7) (.seq (skipUnary 0) (.seq Degree.both restore))

theorem inspect_run (r t : Rows n) :
    RunsTo inspect (State.initial (encodeInput r t))
      ((State.initial (encodeInput r t)).set 1 (ones (actualDegree r t)))
      (69*(encodeInput r t).length + 10) := by
  let w := encodeInput r t
  let s := State.initial w
  have save := copy_exec s (i := 0) (j := 6) (k := 7)
    (by decide) (by decide) (by decide) rfl
  rw [show s.reg 0 = w from rfl, show s.reg 6 = [] from rfl, List.append_nil] at save
  have head := skipUnary_exec (s.set 6 w) (i := 0) n ((Codec.rowPair n).put (r,t)) rfl
  let u := (s.set 6 w).set 0 ((Codec.rowPair n).put (r,t))
  have scan := Degree.both_exec u r t [] 0 (by simp [u]) rfl rfl ⟨rfl,rfl,rfl⟩
  rw [Nat.zero_max] at scan
  let v := (u.set 0 []).set 1 (ones (actualDegree r t))
  have back := restore_exec v w rfl rfl rfl
  have h := save.within.seq (head.within.seq (scan.seq back.within))
  have finish : (v.set 6 []).set 0 w = s.set 1 (ones (actualDegree r t)) := by
    simp only [v, u, State.swap_set _ (show 1 ≠ 6 by decide),
      State.swap_set _ (show 0 ≠ 6 by decide), State.set_set,
      State.swap_set _ (show 1 ≠ 0 by decide), s.set_eq (show s.reg 6 = [] from rfl),
      s.set_eq (show s.reg 0 = w from rfl)]
  rw [finish] at h
  exact h.mono (by unfold w; rw [encodeInput, List.length_append, Codec.nat_length]; omega)

end GI.RAM.GraphControl
