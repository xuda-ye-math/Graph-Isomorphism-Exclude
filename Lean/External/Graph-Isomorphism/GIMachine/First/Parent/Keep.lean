module

public import GIMachine.First.Layout

@[expose] public section

/-!
# Saving an entire packet while computing a prefix

A copy is processed in register one with all the procedure's scratch
registers relocated above the caller. Two transfers place the result
before the original word. Neither transfer needs a delimiter.
-/

namespace GI.RAM.First.Parent

def attach := Program.seq (transfer 1 2) (transfer 2 0)

theorem attach_run (s : State) (w : Bits) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) :
    RunsTo attach (s.set 1 w) (s.set 0 (w ++ s.reg 0)) (10*w.length+3) := by
  have h := (transfer_exec (s.set 1 w) (show 1 ≠ 2 by decide) w (State.set_here ..)).seq
    (transfer_exec _ (show 2 ≠ 0 by decide) w.reverse (by simp [h₂]))
  simp (disch := decide) only [State.set_set,State.set_other,State.set_eq _ h₁,State.set_eq _ h₂,
    h₂,List.append_nil,List.length_reverse,List.reverse_reverse] at h
  exact h.within.mono (by omega)

def preserve (k : ℕ) (P : Program) :=
  Program.seq (copy 0 1 2) (.seq (relocate 1 (30+k) P) attach)

theorem preserve_run {P : Program} {k b : ℕ} {u v : Bits}
    (run : ∀ s, low s → high (30+k+30) s → RunsTo P (s.set 0 u) (s.set 0 v) b)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (preserve k P) (s.set 0 u) (s.set 0 (v ++ u))
      (b + 13*u.length + 10*v.length + 8) := by
  let t := s.set 0 u
  have h₁ : t.reg 1 = [] := hl 1 (by decide)
  have h₂ : t.reg 2 = [] := hl 2 (by decide)
  have c := copy_exec t (show 0 ≠ 1 by decide) (show 0 ≠ 2 by decide) (by decide) h₂
  rw [h₁,List.append_nil,show t.reg 0 = u from State.set_here ..] at c
  have he (i : ℕ) (hi : 30+k ≤ i) : (t.set 1 u).reg i = [] := by
    rw [State.set_other _ (show i ≠ 1 by omega)]
    unfold t
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh _ hi
  have m := relocate_run 1 (30+k) P u v b run (t.set 1 u) (State.set_here ..) he (by omega)
  rw [State.set_set] at m
  have a := attach_run t v h₁ h₂
  unfold t at a
  rw [State.set_here,State.set_set] at a
  exact (c.within.seq (m.seq a)).mono (by omega)

end GI.RAM.First.Parent
