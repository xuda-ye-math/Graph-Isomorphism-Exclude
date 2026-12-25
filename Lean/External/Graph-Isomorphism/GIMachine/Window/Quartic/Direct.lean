module

public import GIMachine.Window.Quartic.Recover
public import GIMachine.Window.Registered
public import GIMachine.WindowInput.Paired

@[expose] public section

/-!
# Fixed bit program for the full faithful intersection

The program takes the existing compact packet, builds the diagonal
instance, calls Luks and restores the original compressed answer.
Only the number of registers reserved for the caller affects the code.
-/

noncomputable section

namespace GI.RAM.QuarticWindow

open GI.Faithful GI.Faithful.Window
open GI.Quartic.Window (algorithm solve solve_correct)

def directProgram (k : ℕ) := Program.seq WindowInput.paired (resolve k)

def directFactor (k : ℕ) := resolveFactor k + 2

/-- The caller can keep arbitrary data in memory and registers 26 to 25+k. -/
theorem direct_run (k e : ℕ) {d : ℕ} (x : Input d) (s : State)
    (h : s.reg 0 = x.payload.encode)
    (he : ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+k ≤ i → s.reg i = []) :
    RunsTo (directProgram k) s (s.set 0 (x.encodeReply (solve e x).1))
      (directFactor k * (solve e x).2^120) := by
  have hp := WindowInput.paired_run x s h (fun i hi hu => he i (.inl ⟨hi, hu⟩))
  have hr := hp.seq (resolve_run x e (Window.scratch.vacant he))
  rw [State.set_set] at hr
  refine hr.mono ?_
  have h₁ := Nat.le_self_pow (by decide : 120 ≠ 0) (solve e x).2
  have h₂ : (task x).size^10 ≤ (solve e x).2 :=
    (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le (task x).small)
      (by decide : 10 ≤ 12)).trans (Actual.power_le algorithm e x)
  have h₃ := minimum x e
  rw [directFactor, Nat.add_mul]
  omega

def externalProgram := Program.seq (directProgram 0) Window.moveResult

theorem direct_external (e : ℕ) {d : ℕ} (x : Input d) :
    RunsIn externalProgram x.payload.encode (x.encodeReply (solve e x).1)
      ((directFactor 0 + 15) * (solve e x).2^120) :=
  Window.include_external (direct_run 0 e x _ rfl (Window.scratch.initial _ _))
    (GI.Quartic.Window.paid e x).1 ((by decide : 0 < 16).trans_le (minimum x e))

/-- One program and one absolute factor serve all group parameters and reserves. -/
theorem direct_exact :
    ∃ (p : Program) (C : ℕ), 0 < C ∧ ∀ e d (x : Input d),
      let r := solve e x
      x.Good r.1 ∧ RunsIn p x.payload.encode (x.encodeReply r.1) (C * r.2^120) :=
  ⟨externalProgram, directFactor 0 + 15, (by decide : 0 < 15).trans_le (Nat.le_add_left _ _),
    fun e _ x =>
    ⟨solve_correct e x, direct_external e x⟩⟩

end GI.RAM.QuarticWindow
