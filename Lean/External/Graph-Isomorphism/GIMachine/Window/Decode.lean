module

public import GIMachine.Window.Answer

@[expose] public section

/-!
# Calling the closed procedure and decoding its answer

The serialized request enters register one. The solver leaves its
answer in zero and clears one. The decoder writes the local answer
back to one. A caller can keep an arbitrary bank of registers between
the fixed scratch space and the start of the stack simulation.
-/

noncomputable section

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window Stacks

def ports (k : ℕ) : Ports := ⟨1,0,25+k,by decide,by omega,by omega⟩

def vacant (k : ℕ) (s : State) := ∀ i, i ≤ 24 ∨ 25+k ≤ i → s.reg i = []

theorem vacant.ports_ready {k : ℕ} {s : State} (h : vacant k s) :
    (ports k).ready s :=
  ⟨h 1 (.inl (by decide)), h 0 (.inl (by decide)), fun i hi => h i (.inr hi)⟩

theorem vacant.decode_ready {k : ℕ} {s : State} (h : vacant k s) : ready s :=
  ⟨⟨⟨⟨h 2 (.inl (by decide)),h 3 (.inl (by decide)),h 4 (.inl (by decide))⟩,
    h 5 (.inl (by decide))⟩,h 6 (.inl (by decide))⟩,
    h 7 (.inl (by decide)),h 8 (.inl (by decide))⟩

def decoded (k : ℕ) := Program.seq (routine (ports k)) readReply

/-- The setup and the charge paid for the particular invocation. -/
def charge (q : Task) := q.setup + (Bridge.algorithm.run q).2

theorem charge_le (q : Task) (c : ℕ) (hp : Bridge.algorithm.Priced c) :
    charge q ≤ 2*q.bound c := by
  rw [charge,two_mul]
  exact Nat.add_le_add (Nat.le_add_right _ _) (hp q)

theorem invoke_actual (q : Task) (P : Ports) {s : State} (hs : P.ready s) :
    RunsTo (routine P) (s.set P.input (start q)) (s.set P.output (finish q))
      (factor P * (charge q)^120) := by
  obtain ⟨tr,hr,htr⟩ := Closed.execution q
  have he := Compiler.internal_run Closed.solver Closed.entry Closed.entry_wf
    (x := Closed.input q) (v := Closed.output q) (tr := tr) hr P hs
  have ha : tr.localCost + (Closed.encode q).length + (Closed.answer q).length + 1 ≤ charge q := by
    have := data_bound q
    unfold charge
    omega
  exact he.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))

theorem decode_exec (q : Task) (k : ℕ)
    {s : State} (h : vacant k s) :
    RunsTo (decoded k) (s.set 1 (start q)) (s.set 1 (q.respond (Bridge.algorithm.run q).1))
      (1 + factor (ports k) * (charge q)^120 + 1200*(q.n+1)^5) := by
  have hd := convert_output q (s.set 0 (finish q)) [] (by simp) h.decode_ready
  rw [State.set_set,State.set_other _ (show 1 ≠ 0 by decide),h 1 (.inl (by decide)),
    State.set_eq _ (h 0 (.inl (by decide))),List.append_nil] at hd
  exact (invoke_actual q (ports k) h.ports_ready).seq hd

theorem lower_setup (q : Task) :
    100*(q.n+1)^6 + 60*q.gens.length ≤ charge q := by
  have h : 0 < (q.n+1)^2 := by positivity
  have ht := Nat.le_mul_of_pos_right (60*q.gens.length) h
  exact (Nat.add_le_add_left ht _).trans (Nat.le_add_right _ _)

theorem lower_power (q : Task) : (q.n+1)^5 ≤ charge q := by
  have h := lower_setup q
  have h₆ : (q.n+1)^5 ≤ (q.n+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem lower_count (q : Task) : q.gens.length + 1 ≤ charge q := by
  have h := lower_setup q
  have h₆ : 0 < (q.n+1)^6 := by positivity
  omega

theorem lower_cost (q : Task) : charge q ≤ (charge q)^120 :=
  Nat.le_self_pow (by decide) _

theorem decoded_actual (q : Task) (k : ℕ)
    {s : State} (h : vacant k s) :
    RunsTo (decoded k) (s.set 1 (start q)) (s.set 1 (q.respond (Bridge.algorithm.run q).1))
      ((factor (ports k) + 1201) * (charge q)^120) := by
  refine (decode_exec q k h).mono ?_
  have h₅ := (lower_power q).trans (lower_cost q)
  have h₁ := (lower_count q).trans (lower_cost q)
  rw [Nat.add_mul]
  omega

theorem decoded_run (q : Task) (k c : ℕ) (hp : Bridge.algorithm.Priced c)
    {s : State} (h : vacant k s) :
    RunsTo (decoded k) (s.set 1 (start q)) (s.set 1 (q.respond (Bridge.algorithm.run q).1))
      ((factor (ports k) + 1201) * (2*q.bound c)^120) :=
  (decoded_actual q k h).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (charge_le q c hp) _))

end GI.RAM.Window
