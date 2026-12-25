module

public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# Taking the maximum of two counters

Subtract the new count from the old one with saturation, then add back a
saved copy of the new count. Temporary space and time depend on the new
count only.
-/

namespace GI.RAM

def maximum (i j k l : Nat) : Program :=
  .seq (copy i k l) (.seq (cancel i j) (transfer k j))

theorem ones_drop (a b : Nat) : (ones b).drop a = ones (b-a) := List.drop_replicate

theorem maximum_exec (s : State) {i j k l : Nat} (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hkl : k ≠ l) (a b : Nat)
    (hi : s.reg i = ones a) (hj : s.reg j = ones b) (hk : s.reg k = []) (hl : s.reg l = []) :
    Executes (maximum i j k l) s ((s.set i []).set j (ones (max a b))) (22*a+7) := by
  have h := copy_exec s hik hil hkl hl
  rw [hi, hk, List.append_nil, ones_length] at h
  have hc := cancel_exec (s.set k (ones a)) hij a (by simp [hik, hi])
  have e := h.seq (hc.seq (transfer_exec _ hjk.symm (ones a) (by simp [hjk.symm, hik.symm])))
  simp only [State.set_other _ hjk, hj, ones_drop, State.swap_set _ hjk,
    State.swap_set _ hik, State.set_set, State.set_here, ones_length, ones_reverse,
    ← ones_add, s.set_eq hk, show a + (b - a) = max a b by omega] at e
  rw [show 22*a+7 = 1 + (13*a+3) + (1 + (4*a+1) + (5*a+1)) by omega]
  exact e

end GI.RAM
