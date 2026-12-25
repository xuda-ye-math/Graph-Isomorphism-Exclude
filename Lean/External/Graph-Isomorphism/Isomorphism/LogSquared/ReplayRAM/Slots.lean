module

public import Isomorphism.LogSquared.ReplayRAM.Transfer

@[expose] public section

/-! # Preserve the caller stack under every local bit computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

def regs (k : ℕ) : Registers :=
  ⟨0,30+k,31+k,by omega,by omega,by omega⟩

def ready (k : ℕ) (s : State) : Prop := high k s ∧ Clean s

variable {k : ℕ} {s : State} (h : ready k s)
include h

theorem mode : s.reg (regs k).mode = [] := h.1 _ (by simp [regs])

theorem room (l : Bits) : high (k+1) (s.set (30+k) l) := by
  intro i hi
  rw [State.set_other _ (show i ≠ 30+k by omega)]
  exact h.1 i (by omega)

theorem clean (l : Bits) : Clean (s.set (30+k) l) := by
  simp only [Clean,State.set_other _ (show 2 ≠ 30+k by omega),
    State.set_other _ (show 3 ≠ 30+k by omega),State.set_other _ (show 4 ≠ 30+k by omega)]
  exact h.2

theorem local_run {p : Program} {u v : Bits} {n : ℕ} (l : Bits)
    (e : Charge p (k+1) u v n) :
    RunsTo p ((regs k).state s u l) ((regs k).state s v l) n := by
  have t := e _ (room h l) (clean h l)
  rw [State.swap_set _ (show 30+k ≠ 0 by omega),State.swap_set _ (show 30+k ≠ 0 by omega)] at t
  exact t

end GI.LogSquared.Replay
end
