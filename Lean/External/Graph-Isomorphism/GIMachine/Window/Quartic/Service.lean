module

public import GIReduce.Bound.Quartic.Window.Closed
public import GIMachine.Window.Packet

@[expose] public section

/-!
# Calling the closed Luks procedure on a binary window

Use the existing packet converters on both sides of the compiled
procedure. All three stages fit in a fixed power of any budget that
covers the observed trace and setup.
-/

noncomputable section

namespace GI.RAM.QuarticWindow

open GI.Faithful.Window GI.RAM.Stacks
open GI.Quartic.Window (algorithm output)
open GI.Quartic.Window.Closed (solver entry entry_wf)

def service (k : ℕ) : Program :=
  .seq WindowInput.convert (.seq (Compiler.block solver entry (Window.ports k)) Window.readReply)

def coefficient (k : ℕ) := Compiler.overhead solver entry (Window.ports k) + 101202

private theorem total_cost (n g F B : ℕ) (h : 100 * (n+1)^6 + 60 * g * (n+1)^2 ≤ B) :
    1 + 100000 * (n+1)^5 * (g+1) + (1 + F * B^120 + 1200 * (n+1)^5) ≤
      (F + 101202) * B^120 := by
  have h₆ : 0 < (n+1)^6 := by positivity
  have hg := Nat.le_mul_of_pos_right (60*g) (by positivity : 0 < (n+1)^2)
  have h₅ : (n+1)^5 ≤ B := by
    have := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 5 ≤ 6)
    omega
  have hc : g+1 ≤ B := by omega
  have hm := Nat.mul_le_mul h₅ hc
  rw [← sq] at hm
  have hp := hm.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 120))
  have hb := Nat.le_self_pow (by decide : 120 ≠ 0) B
  rw [Nat.mul_assoc 100000, Nat.add_mul]
  omega

variable (q : Task) (k : ℕ) {s : State} (h : Window.vacant k s)
    {B : ℕ} (hp : q.setup + (algorithm.run q).2 ≤ B)

include h hp

/-- The virtual input and output ports are registers one and zero. -/
theorem invoke :
    RunsTo (Compiler.block solver entry (Window.ports k)) (s.set 1 (Window.start q))
      (s.set 0 (Compiler.wire Closed.outputType (output q)))
      (Compiler.overhead solver entry (Window.ports k) * B^120) := by
  obtain ⟨tr, hr, ht⟩ := GI.Quartic.Window.Closed.execution q
  have he := Compiler.internal_run solver entry entry_wf (x := Closed.input q) (v := output q)
    (tr := tr) hr (Window.ports k) h.ports_ready
  have ha : tr.localCost + (Closed.encode q).length + (GI.Quartic.Window.Closed.answer q).length +
      1 ≤ B := by
    have := GI.Quartic.Window.Closed.data_bound q
    omega
  exact he.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))

/-- The local packet enters register zero and the reply leaves in one.
Memory and caller registers are restored. -/
theorem service_run :
    RunsTo (service k) (s.set 0 q.encode) (s.set 1 (q.respond (algorithm.run q).1))
      (coefficient k * B^120) := by
  have hi := WindowInput.convert_run q [] (s.set 0 q.encode) (by simp)
    (show WindowInput.ready _ from fun i hl hu => by
      rw [State.set_other _ (show i ≠ 0 by omega)]
      exact h.input_ready i hl hu)
  rw [State.set_set, State.set_eq _ (h 0 (.inl (by decide))),
    State.set_other _ (show 1 ≠ 0 by decide), h 1 (.inl (by decide)), List.append_nil] at hi
  obtain ⟨ha, hs⟩ := GI.Quartic.Window.proper q
  have ho := Window.convert_reply q (output q) ha hs
    (s.set 0 (Compiler.wire Closed.outputType (output q))) [] (by simp) h.decode_ready
  rw [State.set_set, State.set_other _ (show 1 ≠ 0 by decide), h 1 (.inl (by decide)),
    State.set_eq _ (h 0 (.inl (by decide))), List.append_nil] at ho
  exact (hi.seq ((invoke q k h hp).seq ho)).mono
    (total_cost q.n q.gens.length _ B ((Nat.le_add_right q.setup _).trans hp))

end GI.RAM.QuarticWindow
