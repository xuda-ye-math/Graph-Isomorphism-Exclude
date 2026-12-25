module

public import GIMachine.Window.Registered
public import GIMachine.WindowInput.Paired

@[expose] public section

/-!
# The full direct intersection routine on numbered bit inputs

This is a literal implementation of the direct solver. The executable
program is independent of the degree, structural parameters and charge
exponent. The internal statement restores all registers except the
single call port. The external statement pays for I/O.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

def directProgram (k : ℕ) := Program.seq WindowInput.paired (resolve k)

theorem direct_run (k e : ℕ) {d : ℕ} (x : Input d) (s : State)
    (h : s.reg 0 = x.payload.encode)
    (he : ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+k ≤ i → s.reg i = []) :
    RunsTo (directProgram k) s
      (s.set 0 (x.encodeReply (GI.Faithful.Window.apply Bridge.algorithm e x).1))
      (directFactor k * ((GI.Faithful.Window.apply Bridge.algorithm e x).2)^120) := by
  have hp := WindowInput.paired_run x s h (fun i hi hu => he i (.inl ⟨hi,hu⟩))
  have hr := hp.seq (resolve_run x e (scratch.vacant he))
  rw [State.set_set] at hr
  exact hr.mono (combine_price x e k)

def externalProgram (k : ℕ) := Program.seq (directProgram k) moveResult

theorem direct_external (k e : ℕ) {d : ℕ} (x : Input d) :
    RunsIn (externalProgram k) x.payload.encode
      (x.encodeReply (GI.Faithful.Window.apply Bridge.algorithm e x).1)
      ((directFactor k + 15) * ((GI.Faithful.Window.apply Bridge.algorithm e x).2)^120) :=
  include_external (direct_run k e x _ rfl (scratch.initial _ _))
    (Actual.io_le Bridge.algorithm e x Bridge.correct)
    ((by decide : 0 < 16).trans_le (minimum x e))

theorem direct_exact :
    ∃ (p : Program) (C : ℕ), 0 < C ∧ ∀ e d (x : Input d),
      let a := GI.Faithful.Window.apply Bridge.algorithm e x
      x.Good a.1 ∧ RunsIn p x.payload.encode (x.encodeReply a.1) (C*a.2^120) := by
  have hp (k : ℕ) : 0 < directFactor k + 15 := by omega
  exact ⟨externalProgram 0,directFactor 0+15,hp 0,fun e _ x =>
    ⟨GI.Faithful.Window.correct Bridge.algorithm e x Bridge.correct,direct_external 0 e x⟩⟩

end GI.RAM.Window
